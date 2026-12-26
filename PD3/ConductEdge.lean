module

public import PD3.CorrectTurn
public import PD3.PortLift

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}

open Current Probe
variable {p K ε : ℝ} {h w : I → Bool} {l m : List I} {S : Schedule I X} {a : I → ℝ}
  {U : Finset X} {τ : Equiv.Perm X} {u : X → X → ℝ}

def failed (G : Ground X) (S : Schedule I X) (l : List I) (K : ℝ) (h : I → Bool) :=
  univ.filter fun x => K < (Flags.count (Flags.incident S x) h:ℝ) ∨
    ∃ e ∈ G.edges, e.Touch x ∧ Flags.count (Flags.opportunities S l e) h = 0

def fired (S : Schedule I X) (l : List I) (w : I → Bool) :=
  univ.filter fun x => ∃ i ∈ l, (S.edge i).Touch x ∧ w i = true

def silent (S : Schedule I X) (U : Finset X) (w : I → Bool) :=
  slice S.circuit.first (dead (S.circuit.perm w) (face S.circuit.first U))

def walls (G : Ground X) (S : Schedule I X) (l : List I) (K : ℝ)
    (U : Finset X) (h w : I → Bool) :=
  silent S U w ∪ (fired S l w ∪ failed G S l K h)

theorem clear_site (c : x ∉ walls G S l K U h w) :
    (S.circuit.first,x) ∉ dead (S.circuit.perm w) (face S.circuit.first U) ∧
    (∀ i ∈ l, (S.edge i).Touch x → w i = false) ∧
    (Flags.count (Flags.incident S x) h : ℝ) ≤ K ∧
    ∀ e ∈ G.edges, e.Touch x → ∃ i ∈ l, S.edge i = e ∧ h i = true := by
  simp only [walls,mem_union,not_or,silent,in_slice,fired,failed,mem_filter,mem_univ,true_and] at c
  refine ⟨c.1,fun i hi b => Bool.eq_false_iff.mpr (fun t => c.2.1 ⟨i,hi,b,t⟩),
    le_of_not_gt c.2.2.1,fun e d t => ?_⟩
  exact Flags.picked S fun q => c.2.2.2 ⟨e,d,t,q⟩

def wireBudget (D : Probe I X) (a : I → ℝ) (K p : ℝ) (e : Bond X) :=
  wireLoss K p * (D.siteEnergy a e.x + D.siteEnergy a e.y)

theorem budget_nn (D : Probe I X) (a : I → ℝ) (r : 0 < p) (t : 0 ≤ K) (e : Bond X) :
    0 ≤ wireBudget D a K p e :=
  mul_nonneg (by unfold wireLoss; positivity)
    (add_nonneg (D.site_nonneg a _) (D.site_nonneg a _))

theorem budget_total (D : Probe I X) (a : I → ℝ) (G : Ground X) (r : 0 < p) (t : 0 ≤ K) :
    (∑ e ∈ G.edges, wireBudget D a K p e) ≤ 8*wireLoss K p *
      refEnergy D.C₀.wiring D.p D.P (GateCharge.spatial D.C₀ a) D.w := by
  unfold wireBudget
  rw [← mul_sum,← D.site_sum,mul_comm 8,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Probe.sum_ends G _ (D.site_nonneg a))
    (by unfold wireLoss; positivity)

theorem budget_local (D : Probe I X) (v : D.Active)
    (e : D.p = Flags.rates p h) (r : 0 < p) (z : p ≤ 1/2) (t : 0 ≤ K)
    (o : D.C.order = l ++ m) (F : X → ℝ) (b : Bond X) (d : b ∈ G.edges)
    (y : ∀ i, D.C₀.edge i = b → F b.y-F b.x = a i) :
    b.cost (walls G D.C l K (insert D.x D.A) h D.w) (D.correctedHeight a F) ≤
      wireBudget D a K p b := by
  unfold Bond.cost
  split
  next f =>
    obtain ⟨bx,cx,jx,mx⟩ := clear_site f.1
    obtain ⟨by',cy,jy,_⟩ := clear_site f.2
    obtain ⟨i,q,rfl,g⟩ := mx b d (Or.inl rfl)
    have hx : (D.C₀.edge i).x ∉ D.holes l := by
      simp only [holes,mem_filter,mem_univ,true_and,not_or,not_not]; exact ⟨bx,cx⟩
    have hy : (D.C₀.edge i).y ∉ D.holes l := by
      simp only [holes,mem_filter,mem_univ,true_and,not_or,not_not]; exact ⟨by',cy⟩
    exact D.tight_edge a v e r z o q hx hy g F (y i rfl) jx jy
  exact budget_nn D a r t _


def lowerCost (B : ℕ) (K p : ℝ) := compareCost B * (8*wireLoss K p)

theorem lowerCost_nn (B : ℕ) (t : 0 ≤ K) (r : 0 < p) : 0 ≤ lowerCost B K p := by
  unfold lowerCost compareCost capacityCost wireLoss
  positivity

theorem covered_bound (g : RangeOK B N J) (b : Ample B) (l₀ : j+6 ≤ J)
    (v : covered C B J 16 j (walls G S l K U h w)) (r : 0 < p) (z : p ≤ 1/2) (t : 0 ≤ K)
    (o : S.order = l ++ m) (y : ∀ x i, G.dist x (S.circuit.edge i).x ≤ reach B j →
      u x (S.circuit.edge i).y-u x (S.circuit.edge i).x = a i)
    (d : ∀ x, G.dist x (τ x) ≤ 1)
    (e : ∀ x z, G.dist (τ x) z ≤ scale B j + 16 → u x z = 1+u (τ x) z)
    (f : 0 < (joint (Flags.rates p h)).mass w) (ε : ℝ) :
    ε*vol X ≤ ε^2*totalTax C B j 16 (walls G S l K U h w) (tariff B) +
      lowerCost B K p * refEnergy S.circuit.wiring (Flags.rates p h) (face S.circuit.first U)
        (GateCharge.spatial S.circuit a) w := by
  obtain ⟨x,hx⟩ : U.Nonempty := by
    by_contra! k
    obtain ⟨y,hy⟩ := v.2 (C.proj 0)
    have m := (clear_site hy.1).1
    simp [k,face,Live] at m
  let D := Probe.mk S (Flags.rates p h) U ∅ x w
  have u₀ : insert D.x D.A = U := insert_eq_of_mem hx
  have h₀ : D.P = face S.circuit.first U := congrArg (face S.circuit.first) u₀
  have p₁ (x) (b : Bond X) (q : b ∈ G.edges) (dist : G.dist x b.x ≤ reach B j) :
      b.cost (walls G S l K U h w) (D.correctedHeight a (u x)) ≤ wireBudget D a K p b := by
    have q₁ := budget_local D f rfl r z t o (u x) b q (a := a)
      (fun i m => by subst b; exact y x i dist)
    rw [u₀] at q₁
    exact q₁
  have a₁ := extended C g b l₀ v (fun x _ => budget_nn D a r t x) p₁ d
    (fun x z q => by rw [correctedHeight,correctedHeight,e x z q,add_assoc]) ε
  have m₁ := budget_total D a G r t
  rw [h₀] at m₁
  rw [lowerCost,mul_assoc (compareCost B)]
  exact a₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left m₁
    (by unfold compareCost capacityCost; positivity)))


end Conduct
end Gap

end PD3
