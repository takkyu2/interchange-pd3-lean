module

public import PD3.TrackCost

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers
open Toth34.Route Toth34.Grid
namespace Gap
namespace Probe

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X)


theorem at_fst (x : X) (j : ℕ) :
    (D.atStep x j).1 = D.C₀.next^[j] D.i₀ := by
  rw [atStep,perm,D.C.follow]

omit [DecidableEq X] [Fintype X] in
theorem no_first (j : ℕ) (b : 0 < j) (s : j < Fintype.card I) :
    D.C₀.next^[j] D.i₀ ≠ D.i₀ := fun t => not_le.mpr s (Nat.le_of_dvd b (D.C.divides j t))

theorem at_next (x : X) (j : ℕ) :
    D.atStep x (j+1) = D.perm false (D.atStep x j) := iterate_succ_apply' ..

theorem at_entry (x : X) : D.atStep x 0 = (D.i₀,x) := rfl

/-- All rows are charged exactly once by following the forced switches
and passing straight through the other ones for a single period. -/
theorem track_onto (u : I × X) :
    ∃ x : X, ∃ j < Fintype.card I, D.atStep x j = u := by
  obtain ⟨i,z⟩ := u
  obtain ⟨j,hj,b⟩ := D.C₀.reaches D.i₀ i
  obtain ⟨⟨k,x⟩,l⟩ := ((D.perm false).surjective.iterate j) (i,z)
  refine ⟨x,j,hj,?_⟩
  have m := l
  rw [perm,D.C.follow] at m
  have eq : k = D.i₀ := (D.C₀.next.injective.iterate j) ((Prod.mk.inj m).1.trans b.symm)
  rw [eq] at l
  exact l

theorem charges (a : D.Active) : ∑ x, D.charge x ≤ 2 := by
  let f : X × Fin (Fintype.card I) → I × X := fun z => D.atStep z.1 z.2
  have b : Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_,by simp [mul_comm]⟩
    intro v
    obtain ⟨x,j,l,e⟩ := D.track_onto v
    exact ⟨(x,⟨j,l⟩),e⟩
  have h := (Equiv.sum_comp (Equiv.ofBijective f b) D.e).trans_le (D.total_e a)
  rw [Fintype.sum_prod_type] at h
  simp only [charge,sum_range]
  exact h

theorem track_clear (t : D.z ∉ D.P) {u : I × X} (h : u ∈ D.read)
    (d : (D.perm false u).1 ≠ D.i₀) : D.perm false u ∈ D.read := by
  have e : D.perm false u = D.C₀.perm D.w u := D.fixed h (fun _ => false)
  rw [e] at d ⊢
  apply (Current.read_step (π := D.C₀.perm D.w) (P := D.P) (U := D.Q)
    (x := D.y) h).resolve_right
  exact fun r => d ((congrArg Prod.fst r).trans (far D.C D.A D.B D.x D.w t).1)

theorem track_start (t : D.z ∉ D.P) {x : X} {j : ℕ} (s : j < Fintype.card I)
    (e : D.atStep x j ∉ D.read) : (D.i₀,x) ∉ D.read := by
  induction j with
  | zero => exact e
  | succ j ih =>
    refine ih (by omega) fun h => e ?_
    rw [D.at_next]
    exact D.track_clear t h (by
      rw [← D.at_next,D.at_fst]
      exact D.no_first _ (Nat.succ_pos _) s)

theorem track_free {x : X} {j : ℕ} (s : j < Fintype.card I)
    (e : (D.i₀,x) ∉ D.read) : D.atStep x j ∉ D.read := by
  induction j with
  | zero => exact e
  | succ j ih =>
    rw [D.at_next]
    intro k
    apply ih (by omega)
    refine D.bypass (fun _ => false) k ?_
    change D.perm false (D.atStep x j) ≠ D.y
    intro g
    rw [← D.at_next] at g
    exact D.no_first _ (Nat.succ_pos _) s
      ((D.at_fst x _).symm.trans (congrArg Prod.fst g))

end Probe
end Gap

end PD3
