module

public import PD3.PortSum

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
  {A a b p : ℝ} {E : Bond X → ℝ}

open Current
variable (D : Probe I X) {ψ : X → X} {Z : Finset X} {l m : List I}
  {h : I → Bool} {K q : ℝ} {u : I × X → ℝ} {z : I × X}

structure Thin (h : I → Bool) (p : ℝ) : Prop where
  active : D.Active
  rates : D.p = Flags.rates p h
  positive : 0 < p
  half : p ≤ 1/2

namespace Thin
variable {D} (v : Thin D h p) (u : I × X → ℝ)
include v

theorem actual_cost (z : I × X) :
    p * (D.stepDiff u z)^2 ≤ D.heatAt u z := by
  obtain ⟨i,x⟩ := z
  have t := D.heat_lower u i x D.w
  rw [D.bare_self] at t
  have a : p ≤ (D.p i).mass (D.w i) := by
    rw [v.rates]
    exact Flags.actual v.positive v.half (by rw [← v.rates]; exact v.active) i
  exact (mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans t

theorem flux_bound (k : D.Idle h u) (x : X) (cap : weight D.C h x ≤ 2+K) :
    D.flux u x ^ 2 ≤ ((2+K)/p) * D.bill u x := by
  obtain ⟨i₁,stop⟩ := k
  have z := v.positive
  let T := (Flags.incident D.C x).filter (fun i => h i = true)
  let U := insert D.i₀ (insert i₁ T)
  have t : (U.card:ℝ) ≤ 2+K := by
    have g : (U.card:ℝ) ≤ T.card+1+1 := by
      exact_mod_cast (card_insert_le D.i₀ (insert i₁ T)).trans
        (Nat.add_le_add_right (card_insert_le i₁ T) 1)
    have p : 2+(T.card:ℝ) ≤ 2+K := cap
    linarith
  have m : D.flux u x = ∑ i ∈ U, |D.stepDiff u (i,x)| := by
    apply (sum_subset (subset_univ U) ?_).symm
    intro i _ hi
    have d : i ≠ D.i₀ := fun r => hi (mem_insert.mpr (.inl r))
    have d₁ : i ≠ i₁ := fun b => hi (mem_insert.mpr (.inr (mem_insert.mpr (.inl b))))
    have f : ¬((D.C.edge i).Touch x ∧ h i = true) := fun r =>
      hi (mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,r.1⟩,r.2⟩)))))
    rw [stop i x d d₁ f,abs_zero]
  rw [m]
  have g := Probe.weighted_cauchy U (fun _ => 1/p) (fun i => D.heatAt u (i,x))
    (fun i => |D.stepDiff u (i,x)|) (fun _ => by positivity)
    (fun i => D.heat_nonneg u (i,x)) (by
      intro i _
      rw [sq_abs,one_div,inv_mul_eq_div]
      apply (le_div_iff₀' z).mpr
      exact v.actual_cost u (i,x))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at g
  exact g.trans (mul_le_mul (div_le_div_of_nonneg_right t z.le)
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => D.heat_nonneg u _))
    (sum_nonneg fun _ _ => D.heat_nonneg u _)
    (div_nonneg ((Nat.cast_nonneg _).trans t) z.le))


theorem crossing
    {i : I} (c : i ∉ D.locked) (d : h i = true) :
    (u (D.C₀.next i,(D.C.edge i).y) - u (i,(D.C.edge i).x))^2 ≤
      (1/p)* D.bill u (D.C.edge i).x := by
  have z := v.positive
  have y := D.heat_lower u i (D.C.edge i).x (fun _ => true)
  have k : (D.bare).perm (fun _ => true) (i,(D.C.edge i).x) =
      (D.C₀.next i,(D.C.edge i).y) := by
    change D.C₀.perm (blend (D.locked) D.w (fun _ => true)) (i,(D.C₀.edge i).x) =
      (D.C₀.next i,(D.C₀.edge i).y)
    simp [Circuit.action,blend,c]
  rw [k] at y
  rw [one_div,inv_mul_eq_div,le_div_iff₀' z]
  have a : p ≤ (D.p i).mass true := by rw [v.rates]; exact Flags.both z v.half d _
  exact (mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans (y.trans
    (single_le_sum (f := fun t => D.heatAt u (t,(D.C.edge i).x))
      (fun t _ => D.heat_nonneg u _) (mem_univ _)))


theorem flux_nn (k : D.Idle h u) (x : X) :
    D.flux u x ^ 2 ≤ (weight D.C h x/p) * D.bill u x :=
  v.flux_bound u k x le_rfl


theorem wire_edge (r : 0 ≤ K) (o : D.C.order = l ++ m)
    (k : D.Idle h u) {f : Bond X} (hf : f ∈ G.edges) :
    f.cost (barriers D G l K h) (D.potentialAt u) ≤
      Probe.wireLoss K p*(D.bill u f.x + D.bill u f.y) := by
  have z := v.positive
  unfold Bond.cost
  split
  next t =>
    obtain ⟨tx,cx,jx,mx⟩ := clear_site t.1
    obtain ⟨ty,cy,jy,_⟩ := clear_site t.2
    obtain ⟨i,g,rfl,w⟩ := mx f hf (Or.inl rfl)
    let x := (D.C.edge i).x
    let y := (D.C.edge i).y
    have bx : x ∉ D.holes l := by
      simp only [Probe.holes,mem_filter,mem_univ,true_and,not_or,not_not]; exact ⟨tx,cx⟩
    have by' : y ∉ D.holes l := by
      simp only [Probe.holes,mem_filter,mem_univ,true_and,not_or,not_not]; exact ⟨ty,cy⟩
    have py := D.bill_nonneg u y
    have d₀ := v.crossing u (D.unlocked o g bx by') w
    have kx := (D.quiet_pair u o g (D.hole_free bx).2).1
    have ky := (D.quiet_pair u o g (D.hole_free by').2).2
    have ax := (pow_le_pow_left₀ (abs_nonneg _) kx 2).trans (v.flux_bound u k x (add_le_add le_rfl jx))
    have ay := (pow_le_pow_left₀ (abs_nonneg _) ky 2).trans (v.flux_bound u k y (add_le_add le_rfl jy))
    rw [sq_abs] at ax ay
    have q := Probe.three_sq (D.potentialAt u x) (D.potentialAt u y) (u (i,x)) (u (D.C₀.next i,y))
    have g := mul_nonneg (by positivity : 0 ≤ 1/p) py
    unfold Probe.wireLoss
    unfold x y at *
    linarith only [q,g,d₀,ax,ay]
  exact mul_nonneg (by unfold Probe.wireLoss; positivity) (add_nonneg (D.bill_nonneg u _) (D.bill_nonneg u _))

theorem wire_grid (r : 0 ≤ K) (o : D.C.order = l ++ m) (k : D.Idle h u) :
    G.energy (barriers D G l K h) (D.potentialAt u) ≤ 8*Probe.wireLoss K p*D.bareWork u := by
  have z := v.positive
  refine (sum_le_sum (fun i hi => v.wire_edge u r o k hi)).trans ?_
  rw [← mul_sum,mul_comm 8,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold Probe.wireLoss; positivity)
  rw [← D.bill_sum]
  exact Probe.sum_ends G _ (D.bill_nonneg u)



end Thin
end Conduct
end Gap

end PD3
