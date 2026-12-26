module

public import PD3.WireCurrent

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S : Type*} [DecidableEq S] [Fintype S]
  {π τ : Equiv.Perm S} {P U V : Finset S} {x y : S}

variable {g f : S → ℝ}

/-- In the first wiring the internal cycle contains x and misses y.
It becomes part of a pin arc in the second wiring. -/
theorem loop_current (a : Flip π τ x y) (h : Clear τ P)
    (i : x ∈ dead π P) (j : y ∉ dead π P)
    (e : ∀ z, z ≠ x → z ≠ y → g z = f z) :
    ∑ z ∈ dead π P, g z =
      g x - f y + headFlow τ P f x - headFlow τ P f y := by
  let H := headFlow τ P f
  let U := dead π P
  have r (z) (hz : z ∈ U) : π z ∉ P :=
    fun hp => disjoint_left.mp (dead_disjoint π P) hp ((dead_closed π P z).mpr hz)
  have step (z) (hz : z ∈ U) :
      g z - (H (π z) - H z) =
      if z = x then g x - f y + H x - H y else 0 := by
    by_cases d : z = x
    · subst z
      have p : τ y ∉ P := by rw [a.right]; exact r _ i
      have m := head_next h p f
      rw [a.right] at m
      unfold H
      rw [m,ite_eq_left rfl]
      ring
    have b : z ≠ y := fun o => j (o ▸ hz)
    have p : τ z ∉ P := by rw [a.rest z d b]; exact r _ hz
    have m := head_next h p f
    rw [a.rest z d b] at m
    unfold H
    rw [m,e z d b,ite_eq_right d]
    ring
  have s := sum_congr rfl step
  rw [sum_sub_distrib,sum_sub_distrib,(closed_dead π P).sum H,sub_self,sub_zero,
    sum_ite_eq',ite_eq_left i] at s
  exact s

def free (π : Equiv.Perm S) (P : Finset S) (g f : S → ℝ) :=
  ∑ z, ((g z ^ 2 - f z ^ 2) + 2*headFlow π P g z*(g z-f z))

def trapped (π : Equiv.Perm S) (P : Finset S) (g f : S → ℝ) :=
  2*(∑ z ∈ dead π P, g z)*(∑ z ∈ dead π P, (g z-f z))

def defect (π : Equiv.Perm S) (P : Finset S) (g f : S → ℝ) :=
  (if Clear π P then free π P g f else 0) +
  (if Single π P then trapped π P g f else 0)

theorem free_pair (π : Equiv.Perm S) (P : Finset S)
    (n : x ≠ y) (e : ∀ z, z ≠ x → z ≠ y → g z = f z) :
    free π P g f =
      ((g x ^ 2 - f x ^ 2) + 2*headFlow π P g x*(g x-f x)) +
      ((g y ^ 2 - f y ^ 2) + 2*headFlow π P g y*(g y-f y)) := by
  unfold free
  rw [flip_sum n (fun z i j => by simp [e z i j])]
  simp

theorem clear_defect (h : Clear π P) (g f : S → ℝ) :
    defect π P g f = free π P g f := by
  have a : ¬Single π P := fun e => e.1.ne_empty (clear_iff.mp h)
  simp [defect,h,a]

theorem trapped_defect (a : Flip π τ x y) (b : ¬Clear π P) (h : ¬Clear τ P)
    (n : x ≠ y) (e : ∀ z, z ≠ x → z ≠ y → g z = f z)
    (r : g x + g y = f x + f y) : defect π P g f = 0 := by
  by_cases c : Single π P
  · rw [defect,ite_eq_right b,ite_eq_left c,trapped,
      flip_sum n (f := fun z => g z-f z) (fun z u v => sub_eq_zero.mpr (e z u v))]
    simp only [same_side a c h]
    split <;> simp [show (g x - f x)+(g y - f y)=0 by linarith]
  simp [defect,c,b]

theorem mixed_cancel (a : Flip π τ x y) (b : ¬Clear π P) (h : Clear τ P)
    (i : x ∈ dead π P) (j : y ∉ dead π P)
    (e : ∀ z, z ≠ x → z ≠ y → g z = f z)
    (r : g x + g y = f x + f y) : defect π P g f + defect τ P f g = 0 := by
  have n : x ≠ y := by rintro rfl; contradiction
  rw [clear_defect h,free_pair _ _ n (fun z u v => (e z u v).symm),
    defect,ite_eq_right b,ite_eq_left (single_of_flip a b h),trapped,
    loop_current a h i j e,
    flip_sum n (f := fun z => g z-f z) (fun z u v => sub_eq_zero.mpr (e z u v)),
    ite_eq_left i,ite_eq_right j,show g y = f x + f y - g x by linarith]
  ring

theorem mixed_defect (a : Flip π τ x y) (b : ¬Clear π P) (h : Clear τ P)
    (e : ∀ z, z ≠ x → z ≠ y → g z = f z)
    (r : g x + g y = f x + f y) : defect π P g f + defect τ P f g = 0 := by
  have c := split_dead a b h
  by_cases i : x ∈ dead π P
  · exact mixed_cancel a b h i (fun j => c (iff_of_true i j)) e r
  exact mixed_cancel a.comm b h (by tauto) i (fun z u v => e z v u) (by linarith)

/-- Antisymmetry for one update, before averaging over any switches. -/
theorem flip_cancel (P : Finset S) (a : Flip π τ x y) (n : x ≠ y)
    (e : ∀ z, z ≠ x → z ≠ y → g z = f z) (r : g x + g y = f x + f y) :
    defect π P g f + defect τ P f g = 0 := by
  have e' := fun z u v => (e z u v).symm
  by_cases b : Clear π P <;> by_cases h : Clear τ P
  · rw [clear_defect b,clear_defect h,free_pair _ _ n e,free_pair _ _ n e',
      head_same a b h e,head_same a.comm b h (fun z i j => e z j i)]
    ring
  · rw [add_comm]; exact mixed_defect a.symm h b e' r.symm
  · exact mixed_defect a b h e r
  rw [trapped_defect a b h n e r,trapped_defect a.symm h b n e' r.symm,add_zero]

end Current

end PD3
