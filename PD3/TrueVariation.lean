module

public import PD3.FlagEnergy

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

omit [Fintype X] [DecidableEq X] in
theorem clock_sum (f : I → ℝ) :
    (∑ j ∈ range (Fintype.card I), f (D.C₀.next^[j] D.i₀)) = ∑ i, f i := by
  let g : Fin (Fintype.card I) → I := fun i => D.C₀.next^[i.val] D.i₀
  have e : Bijective g := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun i => ?_,by simp⟩
    obtain ⟨j,h,r⟩ := D.C₀.reaches D.i₀ i
    exact ⟨⟨j,h⟩,r⟩
  rw [sum_range]
  exact Equiv.sum_comp (Equiv.ofBijective g e) f

omit [Fintype X] in
theorem quiet_delta {m : List I} (a : D.C.order = l ++ m)
    {x : X} (b : D.calm l x) {k : ℕ} (d : k ≤ l.length) :
    |u (D.C₀.next^[k] D.i₀,x) - D.potentialAt u x| ≤ D.flux u x := by
  let g := fun j => u (D.C₀.next^[j] D.i₀,x)
  have q : k ≤ Fintype.card I := by rw [← D.C.length,a,List.length_append]; omega
  have e (j : ℕ) (hj : j < k) :
      g (j+1) - g j = D.stepDiff u (D.C₀.next^[j] D.i₀,x) := by
    unfold g stepDiff
    rw [iterate_succ_apply']
    by_cases t : (D.C₀.edge (D.C₀.next^[j] D.i₀)).Touch x
    · have r := b _ (D.prefix_at a (hj.trans_le d)) t
      simp [truePerm,Circuit.action,r]
    rw [D.C₀.fixed _ _ _ t]
  change |g k - g 0| ≤ _
  rw [← sum_range_sub g,flux,← D.clock_sum (fun i => |D.stepDiff u (i,x)|)]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono q)
    (fun _ _ _ => abs_nonneg _))
  exact le_of_eq (sum_congr rfl fun j hj => congrArg abs (e _ (mem_range.mp hj)))

omit [Fintype X] in
theorem quiet_pair {m : List I} (a : D.C.order = l ++ m) {i : I} (g : i ∈ l)
    {x : X} (b : D.calm l x) :
    |u (i,x) - D.potentialAt u x| ≤ D.flux u x ∧
    |u (D.C₀.next i,x) - D.potentialAt u x| ≤ D.flux u x := by
  obtain ⟨j,hj,rfl⟩ : ∃ j < l.length, D.C₀.next^[j] D.i₀ = i := by
    rw [D.prefix_trace a] at g
    simpa [trace] using g
  exact ⟨D.quiet_delta u a b hj.le,by rw [← iterate_succ_apply' D.C₀.next j]; exact D.quiet_delta u a b hj⟩

def legChange (x : X) := |D.potentialAt u (D.C.spatial D.w x) - D.potentialAt u x|

theorem total_change :
    ∑ x, D.legChange u x ≤ ∑ x, D.flux u x := by
  let f := fun j x => D.truePerm^[j] (D.i₀,x)
  have e (x) : D.legChange u x ≤ ∑ j ∈ range (Fintype.card I), |D.stepDiff u (f j x)| := by
    let g := fun j => u (f j x)
    have v : f (Fintype.card I) x = (D.i₀,D.C.spatial D.w x) := by
      simpa using D.C.repeat_period D.w 1 x
    rw [legChange,potentialAt,← v]
    change |g (Fintype.card I) - g 0| ≤ _
    rw [← sum_range_sub g]
    apply le_trans (abs_sum_le_sum_abs ..)
    exact le_of_eq (sum_congr rfl fun j _ => by simp [g,f,stepDiff,iterate_succ_apply'])
  apply (sum_le_sum (fun x _ => e x)).trans
  simp only [flux]
  rw [sum_comm,sum_comm (s := univ) (t := univ),
    ← D.clock_sum (fun i => ∑ x, |D.stepDiff u (i,x)|)]
  apply sum_le_sum
  intro j _
  let y := fun x => (f j x).2
  have t (x) : f j x = (D.C₀.next^[j] D.i₀,y x) := by
    refine Prod.ext ?_ rfl
    rw [show f j x = ((D.C₀.perm D.w)^[j]) (D.i₀,x) by rfl,D.C.follow]
  have d : Injective y := by
    intro x z h
    have g : f j x = f j z := by rw [t x,t z,h]
    exact (Prod.mk.inj (D.truePerm.injective.iterate j g)).2
  let σ := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp d)
  exact le_of_eq ((sum_congr rfl fun x _ => congrArg (fun z => |D.stepDiff u z|) (t x)).trans
    (Equiv.sum_comp σ (fun z => |D.stepDiff u (D.C₀.next^[j] D.i₀,z)|)))

end Probe
end Gap

end PD3
