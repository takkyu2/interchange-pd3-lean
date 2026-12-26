module

public import Toth34.Gate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S : Type*} [DecidableEq S] [Fintype S]
  {π τ : Equiv.Perm S} {P U V : Finset S} {x y : S}

/-- Invariant under the wired permutation, without any condition on gates. -/
def Closed (π : Equiv.Perm S) (U : Finset S) := ∀ z, π z ∈ U ↔ z ∈ U

def Clear (π : Equiv.Perm S) (P : Finset S) := ∀ z, Live π P z

def Single (π : Equiv.Perm S) (P : Finset S) :=
  (dead π P).Nonempty ∧ ∀ U ⊆ dead π P, Closed π U → U.Nonempty → U = dead π P

omit [Fintype S] in
theorem Closed.sdiff (h : Closed π U) (g : Closed π V) : Closed π (U \ V) := by
  intro z
  simp only [Finset.mem_sdiff,h z,g z]

omit [Fintype S] [DecidableEq S] in
theorem Closed.inverse (h : Closed π U) : Closed π.symm U := by
  intro z
  simpa using (h (π.symm z)).symm

omit [Fintype S] in
theorem Closed.sum (h : Closed π U) (F : S → ℝ) :
    ∑ z ∈ U, F (π z) = ∑ z ∈ U, F z := by
  have a : U.image π = U := by
    ext z
    rw [mem_image]
    refine ⟨?_,fun hz => ⟨π.symm z,h.inverse z |>.mpr hz,π.apply_symm_apply z⟩⟩
    rintro ⟨w,hw,rfl⟩
    exact (h w).mpr hw
  exact (sum_image (f := F) π.injective.injOn).symm.trans (congrArg (fun A => ∑ z ∈ A, F z) a)

omit [DecidableEq S] in
theorem Closed.sub_dead (h : Closed π U) (g : Disjoint P U) : U ⊆ dead π P := by
  intro z hz
  apply mem_dead.mpr
  rintro ⟨k,hk⟩
  refine disjoint_left.mp g hk ?_
  clear hk
  induction k with
  | zero => exact (h _).mpr hz
  | succ k ih => rw [iterate_succ_apply']; exact (h _).mpr ih

theorem closed_dead (π : Equiv.Perm S) (P : Finset S) : Closed π (dead π P) :=
  dead_closed π P

omit [DecidableEq S] in
theorem clear_iff : Clear π P ↔ dead π P = ∅ := by
  simp [Clear,Finset.eq_empty_iff_forall_notMem]

omit [DecidableEq S] in
theorem dead_nonempty (b : ¬Clear π P) : (dead π P).Nonempty :=
  nonempty_iff_ne_empty.mpr (mt clear_iff.mpr b)

theorem Clear.inverse (h : Clear π P) : Clear π.symm P := by
  rw [clear_iff]
  have a := (closed_dead π.symm P).inverse.sub_dead (dead_disjoint π.symm P)
  simpa [clear_iff.mp h] using a

omit [DecidableEq S] in
theorem Clear.no_closed (h : Clear π P) (c : Closed π U) (p : Disjoint P U) :
    U = ∅ := by
  simpa [clear_iff.mp h] using c.sub_dead p

omit [Fintype S] in
theorem transfer_closed (a : Flip π τ x y) (c : Closed π U) (h : x ∈ U ↔ y ∈ U) :
    Closed τ U := by
  intro z
  by_cases b : z = x
  · rw [b,a.left,c y,h]
  by_cases d : z = y
  · rw [d,a.right,c x,h]
  rw [a.rest z b d,c z]

omit [Fintype S] in
theorem flip_sum (hxy : x ≠ y) {f : S → ℝ} (nf : ∀ z, z ≠ x → z ≠ y → f z = 0)
    (U : Finset S) :
    ∑ z ∈ U, f z = (if x ∈ U then f x else 0) + (if y ∈ U then f y else 0) := by
  have e (z) : f z = (if z = x then f x else 0) + (if z = y then f y else 0) := by
    by_cases p : z = x
    · simp [p,hxy]
    by_cases q : z = y
    · simp [q,hxy.symm]
    simp [p,q,nf z p q]
  rw [sum_congr rfl (fun z _ => e z),sum_add_distrib]
  simp

omit [Fintype S] in
theorem crossing (a : Flip π τ x y) (c : Closed π U) (d : Closed τ V)
    (k : ¬(x ∈ U ↔ y ∈ U)) : x ∈ V ↔ y ∈ V := by
  have n : x ≠ y := by rintro rfl; exact k Iff.rfl
  let F := fun z => ind (z ∈ U)
  have e (z) : F (π z) = F z := by simp only [F,c z]
  have b := flip_sum n (f := fun z => F (τ z)-F z)
    (fun z p q => by rw [a.rest z p q,e,sub_self]) V
  rw [sum_sub_distrib,d.sum F,sub_self,a.left,a.right,e,e] at b
  by_cases i : x ∈ U <;> by_cases j : y ∈ U <;> simp [F,i,j] at k b
  all_goals split_ifs at b <;> norm_num at b
  all_goals tauto

theorem splits (a : Flip π τ x y) (h : Clear τ P)
    (c : Closed π U) (p : U ⊆ dead π P) (n : U.Nonempty) :
    ¬ (x ∈ U ↔ y ∈ U) := by
  intro e
  exact n.ne_empty (h.no_closed (transfer_closed a c e)
    (disjoint_of_subset_right p (dead_disjoint π P)))

theorem split_dead (a : Flip π τ x y) (b : ¬Clear π P) (h : Clear τ P) :
    ¬(x ∈ dead π P ↔ y ∈ dead π P) :=
  splits a h (closed_dead π P) (Subset.refl _) (dead_nonempty b)

theorem single_of_flip (a : Flip π τ x y) (b : ¬Clear π P) (h : Clear τ P) :
    Single π P := by
  refine ⟨dead_nonempty b,fun U u c n => ?_⟩
  have hx := splits a h c u n
  have hy := split_dead a b h
  by_contra e
  obtain ⟨z,hz,ne⟩ := not_subset.mp (fun d => e (Subset.antisymm u d))
  have v := splits a h ((closed_dead π P).sdiff c) sdiff_subset
    ⟨z,Finset.mem_sdiff.mpr ⟨hz,ne⟩⟩
  have ix : x ∈ U → x ∈ dead π P := fun o => u o
  have iy : y ∈ U → y ∈ dead π P := fun o => u o
  simp only [Finset.mem_sdiff] at v
  tauto

theorem same_side (a : Flip π τ x y) (b : Single π P) (h : ¬Clear τ P) :
    x ∈ dead π P ↔ y ∈ dead π P := by
  by_contra e
  have q := crossing a (closed_dead π P) (closed_dead τ P) e
  have c := transfer_closed a.symm (closed_dead τ P) q
  have f := b.2 _ (c.sub_dead (dead_disjoint τ P)) c (dead_nonempty h)
  rw [f] at q
  contradiction

end Current

end PD3
