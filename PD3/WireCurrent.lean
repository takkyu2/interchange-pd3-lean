module

public import PD3.ClosedWire

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S : Type*} [DecidableEq S] [Fintype S]
  {π τ : Equiv.Perm S} {P U V : Finset S} {x y : S}

/-- Remaining current up to the first pin strictly ahead. -/
def tailFlow (π : Equiv.Perm S) (P : Finset S) (g : S → ℝ) (x : S) :=
  ∑ j ∈ range (lag π P x+1), g (π^[j] x)

/-- Current arriving at the input of a wire, reset at a pin. -/
def headFlow (π : Equiv.Perm S) (P : Finset S) (g : S → ℝ) (x : S) :=
  if x ∈ P then 0 else tailFlow π.symm P (fun z => g (π.symm z)) x

variable {g f : S → ℝ}

omit [Fintype S] in
theorem tail_pin (e : π x ∈ P) (g : S → ℝ) : tailFlow π P g x = g x := by
  have a := lag_le (π := π) (x := x) (k := 0) e
  simp [tailFlow,Nat.eq_zero_of_le_zero a]

omit [Fintype S] in
theorem tail_next (a : Live π P x) (e : π x ∉ P) (g : S → ℝ) :
    tailFlow π P g x = g x + tailFlow π P g (π x) := by
  rw [tailFlow,lag_succ a e,sum_range_succ',add_comm]
  rfl

omit [Fintype S] in
theorem head_pin (e : x ∈ P) (π : Equiv.Perm S) (g : S → ℝ) :
    headFlow π P g x = 0 := ite_eq_left e

theorem head_next (h : Clear π P) (e : π x ∉ P) (g : S → ℝ) :
    headFlow π P g (π x) = headFlow π P g x + g x := by
  let u := fun z => g (π.symm z)
  rw [headFlow,ite_eq_right e]
  by_cases r : x ∈ P
  · rw [tail_pin (π := π.symm) (x := π x) (by simpa),π.symm_apply_apply,
      head_pin r,zero_add]
  rw [tail_next (h.inverse (π x)) (by simpa),π.symm_apply_apply,headFlow,ite_eq_right r,
    add_comm]

def carried (π : Equiv.Perm S) (P : Finset S) (g : S → ℝ) (z : S) :=
  (if z ∈ P then 0 else tailFlow π P g z ^ 2) + 2 * headFlow π P g z * tailFlow π P g z

theorem balance_one (h : Clear π P) (g : S → ℝ) (z : S) :
    g z ^ 2 + 2*headFlow π P g z*g z =
      (if z ∈ P then tailFlow π P g z ^ 2 else 0) + carried π P g z - carried π P g (π z) := by
  unfold carried
  by_cases p : π z ∈ P
  · rw [head_pin p,tail_pin p,ite_eq_left p]
    split <;> ring
  rw [head_next h p,tail_next (h z) p,ite_eq_right p]
  split <;> ring

theorem arc_squares (h : Clear π P) (g : S → ℝ) :
    ∑ z, (g z ^ 2 + 2*headFlow π P g z*g z) = ∑ z ∈ P, tailFlow π P g z ^ 2 := by
  rw [sum_congr rfl (fun z _ => balance_one h g z),sum_sub_distrib,sum_add_distrib,
    Equiv.sum_comp π (carried π P g),add_sub_cancel_right,← sum_filter]
  simp

theorem head_same (a : Flip π τ x y) (b : Clear π P) (c : Clear τ P)
    (e : ∀ z, z ≠ x → z ≠ y → g z = f z) :
    headFlow π P g x = headFlow τ P f x := by
  by_contra d
  let Q := univ.filter fun z =>
    headFlow π P g z ≠ headFlow τ P f z ∧
      lag π P x ≤ lag π P z ∧ lag τ P x ≤ lag τ P z
  have n : Q.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,d,le_rfl,le_rfl⟩⟩
  obtain ⟨v,hv,maximal⟩ := exists_max_image Q (lag π P) n
  obtain ⟨_,diff,lt₁,lt₂⟩ := mem_filter.mp hv
  have p : v ∉ P := by intro q; exact diff (by rw [head_pin q,head_pin q])
  obtain ⟨z,rfl⟩ := π.surjective v
  have l := lag_succ (b z) p
  have zx : z ≠ x := by rintro rfl; omega
  have zy : z ≠ y := by
    intro r
    have k : τ x = π z := by rw [r,a.left]
    have t := lag_succ (c x) (show τ x ∉ P by rwa [k])
    rw [k] at t
    omega
  have k := a.rest z zx zy
  have q : τ z ∉ P := by rwa [k]
  have t := lag_succ (c z) q
  rw [k] at t
  have dz : headFlow π P g z ≠ headFlow τ P f z := by
    intro o
    have w := head_next c q f
    rw [k] at w
    exact diff (by rw [head_next b p,w,e z zx zy,o])
  have r := maximal z (mem_filter.mpr ⟨mem_univ _,dz,by omega,by omega⟩)
  omega

end Current

end PD3
