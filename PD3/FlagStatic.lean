module

public import PD3.TrueVariation

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) (A : Finset I) (u : I × X → ℝ)
  {G : Ground X} {low K : ℝ} {h : I → Bool} {l : List I}

theorem trial (e : D.p = Flags.rates low h) (z : 0 < low) (b : low ≤ 1/2)
    {i : I} (c : i ∉ D.bits ∪ A) (d : h i = true) :
    (u (D.C₀.next i,(D.C.edge i).y) - u (i,(D.C.edge i).x))^2 ≤
      (1/low)* D.spend A u (D.C.edge i).x := by
  have y := D.energy_at A u i (D.C.edge i).x (fun _ => true)
  have k : (D.reset A).perm (fun _ => true) (i,(D.C.edge i).x) =
      (D.C₀.next i,(D.C.edge i).y) := by
    change D.C₀.perm (blend (D.bits ∪ A) D.w (fun _ => true)) (i,(D.C₀.edge i).x) =
      (D.C₀.next i,(D.C₀.edge i).y)
    simp [Circuit.action,blend,c]
  rw [k] at y
  rw [one_div,inv_mul_eq_div,le_div_iff₀' z]
  have a : low ≤ (D.p i).mass true := by rw [e]; exact Flags.both z b d _
  exact (mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans (y.trans
    (single_le_sum (f := fun t => D.unitEnergy A u (t,(D.C.edge i).x))
      (fun t _ => D.unit_nonnegative A u _) (mem_univ _)))

def constant (K low : ℝ) := 3*((1+K)/low)+3*(1/low)

theorem good_edge (a : D.Active) (e : D.p = Flags.rates low h)
    (z : 0 < low) (b : low ≤ 1/2) (c : Flags.Complete D.C G l K h) (k : D.stable A u)
    (r : 0 ≤ K) {m : List I} (o : D.C.order = l ++ m) (t : ∀ i ∈ l, i ∉ A)
    {O : Finset X} (v : D.walls l ⊆ O) {f : Bond X} (hf : f ∈ G.edges) :
    f.cost O (D.potentialAt u) ≤ constant K low*(D.spend A u f.x + D.spend A u f.y) := by
  obtain ⟨i,g,rfl,w⟩ := c.1 f hf
  let x := (D.C.edge i).x
  let y := (D.C.edge i).y
  have px := D.spend_nonnegative A u x
  have py := D.spend_nonnegative A u y
  unfold Bond.cost
  split
  next f =>
    have bx : x ∉ D.walls l := fun m => f.1 (v m)
    have by' : y ∉ D.walls l := fun m => f.2 (v m)
    have d := D.unasked o g bx by'
    have p := D.trial A u e z b (mt mem_union.mp (not_or.mpr ⟨d,t i g⟩)) w
    have kx := (D.quiet_pair u o g (D.outside bx).2).1
    have ky := (D.quiet_pair u o g (D.outside by').2).2
    have ax := (pow_le_pow_left₀ (abs_nonneg _) kx 2).trans (D.flux_sq A u a e z b c k x)
    have ay := (pow_le_pow_left₀ (abs_nonneg _) ky 2).trans (D.flux_sq A u a e z b c k y)
    rw [sq_abs] at ax ay
    have q := three_sq (D.potentialAt u x) (D.potentialAt u y) (u (i,x)) (u (D.C₀.next i,y))
    have g := mul_nonneg (by positivity : 0 ≤ 1/low) py
    unfold constant
    unfold x y at *
    linarith only [q,g,p,ax,ay]
  exact mul_nonneg (by unfold constant; positivity) (add_nonneg px py)

theorem sum_ends (G : Ground X) (f : X → ℝ) (h : ∀ x, 0 ≤ f x) :
    ∑ e ∈ G.edges, (f e.x + f e.y) ≤ 8*∑ x, f x := by
  have r (e : Bond X) : f e.x + f e.y = ∑ x, ind (e.Touch x) * f x := by
    have g (x : X) : ind (e.Touch x) = ind (x = e.x) + ind (x = e.y) := by
      by_cases b : x = e.x
      · simp [b,Bond.Touch,e.ne]
      simp [Bond.Touch,b]
    simp only [g,add_mul,sum_add_distrib]
    simp [ind]
  simp_rw [r]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sum_mul,Flags.sum_mark]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree x) (h x)

theorem grid_bound (a : D.Active) (e : D.p = Flags.rates low h)
    (z : 0 < low) (b : low ≤ 1/2) (c : Flags.Complete D.C G l K h) (k : D.stable A u)
    (r : 0 ≤ K) {m : List I} (o : D.C.order = l ++ m) (t : ∀ i ∈ l, i ∉ A)
    {O : Finset X} (v : D.walls l ⊆ O) :
    G.energy O (D.potentialAt u) ≤ (8*constant K low)*D.work A u := by
  refine (sum_le_sum (fun i hi => D.good_edge A u a e z b c k r o t v hi)).trans ?_
  rw [← mul_sum,mul_comm 8,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold constant; positivity)
  rw [← D.spend_sum]
  exact sum_ends G _ (D.spend_nonnegative A u)

end Probe
end Gap

end PD3
