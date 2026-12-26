module

public import PD3.ReadShape
public import PD3.TwoStarts

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Route Current
namespace Splice

variable {S : Type} [DecidableEq S] [Fintype S]
  {π τ : Equiv.Perm S} {P : Finset S} {a b x y : S} {i j k r : ℕ}

omit [Fintype S] in
theorem before_end (h : k ≤ lag π P a) : π^[k] a ∈ inputs π P a :=
  mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩

omit [Fintype S] in
theorem initial_long (ha : a ∈ P) : Long π a (lag π P a) :=
  fun i hi e => before_lag hi (show π^[i] (π a) ∈ P from e.symm ▸ ha)

omit [Fintype S] in
theorem no_cross (ha : a ∈ P) (hb : b ∈ P) (d : a ≠ b)
    (u : i ≤ lag π P a) (v : j ≤ lag π P b) : π^[i] a ≠ π^[j] b :=
  fun e => d (input_unique ha hb (before_end u) (e.symm ▸ before_end v))

omit [Fintype S] in
theorem before_ne (ha : a ∈ P) (e : i < j) (h : j ≤ lag π P a) : π^[i] a ≠ π^[j] a := by
  intro y
  have t : π^[j-i] a = a := π.injective.iterate i (by
    rw [← iterate_add_apply,Nat.add_sub_of_le e.le,y])
  exact initial_long (π := π) ha (j-i-1) (by omega) (by rw [show j-i-1+1 = j-i by omega,t])

/-- Cut positions are the inputs to the two exchanged arrows. -/
structure Cut (π τ : Equiv.Perm S) (P : Finset S) (a b : S) (i j : ℕ) : Prop where
  ha : a ∈ P
  hb : b ∈ P
  ne : a ≠ b
  ia : i ≤ lag π P a
  jb : j ≤ lag π P b
  flip : Flip π τ (π^[i] a) (π^[j] b)

namespace Cut
variable (c : Cut π τ P a b i j)
include c

omit [Fintype S] in
theorem comm : Cut π τ P b a j i :=
  ⟨c.hb,c.ha,c.ne.symm,c.jb,c.ia,c.flip.comm⟩

omit [Fintype S] in
theorem front (h : k ≤ i) : τ^[k] a = π^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',ih (by omega),iterate_succ_apply']
    exact c.flip.rest _ (before_ne c.ha h c.ia)
      (no_cross c.ha c.hb c.ne ((show k ≤ i by omega).trans c.ia) c.jb)

omit [Fintype S] in
theorem back (h : j+k ≤ lag π P b) : τ^[i+k+1] a = π^[j+k+1] b := by
  induction k with
  | zero =>
    rw [Nat.add_zero,Nat.add_zero,iterate_succ_apply',c.front le_rfl,
      iterate_succ_apply',c.flip.left]
  | succ k ih =>
    have l := ih (by omega)
    simp only [← Nat.add_assoc]
    rw [iterate_succ_apply' τ,l,iterate_succ_apply' π (j+k+1)]
    exact c.flip.rest _ (no_cross c.hb c.ha c.ne.symm h c.ia)
      (before_ne c.hb (by omega) h).symm

omit [Fintype S] in
theorem final_step :
    τ^[i+(lag π P b-j)+1] a = tip π P b := by
  rw [c.back (Nat.add_sub_of_le c.jb).le,Nat.add_sub_of_le c.jb,iterate_succ_apply,Current.tip]

theorem length_eq : lag τ P a + j = lag π P b + i := by
  have v := c.final_step
  rw [iterate_succ_apply] at v
  have u := lag_le (π := τ) (P := P) (x := a) (k := i+(lag π P b-j)) (by
    rw [v]; exact tip_pin (pin_live π c.hb))
  have w := (pin_live τ c.ha).mem
  rw [← iterate_succ_apply] at w
  have e : i ≤ lag τ P a := by
    by_contra! h
    rw [c.front h,iterate_succ_apply] at w
    exact before_lag (lt_of_lt_of_le h c.ia) w
  let k := lag τ P a - i
  have k₁ : i+k = lag τ P a := Nat.add_sub_of_le e
  have k₂ : j+k ≤ lag π P b := by have := c.jb; omega
  rw [← k₁,c.back k₂,iterate_succ_apply] at w
  have a' := lag_le w
  omega

theorem reverse : Cut τ π P a b i j := by
  have e := c.length_eq
  have f := c.comm.length_eq
  have la := c.ia
  have lb := c.jb
  refine ⟨c.ha,c.hb,c.ne,by omega,by omega,?_⟩
  rw [c.front le_rfl,c.comm.front le_rfl]
  exact c.flip.symm

theorem swaps : tip τ P a = tip π P b := by
  have k := c.length_eq
  rw [Current.tip,show lag τ P a = i+(lag π P b-j) by have := c.jb; omega,
    ← iterate_succ_apply,c.final_step]

theorem unchanged (hx : x ∈ P) (u : x ≠ a) (v : x ≠ b) :
    lag τ P x = lag π P x ∧ tip τ P x = tip π P x ∧ inputs τ P x = inputs π P x := by
  refine inputs_eq (pin_live π hx) fun z hz => (c.flip.rest z ?_ ?_).symm
  · exact fun e => u (input_unique hx c.ha hz (e.symm ▸ before_end c.ia))
  exact fun e => v (input_unique hx c.hb hz (e.symm ▸ before_end c.jb))

theorem successor (hx : x ∈ P) : tip τ P x = tip π P (Equiv.swap a b x) := by
  by_cases h : x = a
  · rw [h,Equiv.swap_apply_left,c.swaps]
  by_cases g : x = b
  · rw [g,Equiv.swap_apply_right,c.comm.swaps]
  rw [Equiv.swap_apply_of_ne_of_ne h g,(c.unchanged hx h g).2.1]

theorem incoming (hx : x ∈ P) (u : i ≤ r) (v : j ≤ r) :
    |(lag τ P x:ℝ) - lag π P (Equiv.swap a b x)| ≤
      if x = a ∨ x = b then (r:ℝ) else 0 := by
  by_cases h : x = a
  · have e : (lag τ P a:ℝ) + j = lag π P b + (i:ℝ) := by exact_mod_cast c.length_eq
    rw [ite_eq_left (Or.inl h),h,Equiv.swap_apply_left,abs_le]
    constructor <;> linarith [Nat.cast_le (α := ℝ) |>.mpr u,Nat.cast_le (α := ℝ) |>.mpr v,
      Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) i]
  by_cases g : x = b
  · have e : (lag τ P b:ℝ) + i = lag π P a + (j:ℝ) := by exact_mod_cast c.comm.length_eq
    rw [ite_eq_left (Or.inr g),g,Equiv.swap_apply_right,abs_le]
    constructor <;> linarith [Nat.cast_le (α := ℝ) |>.mpr u,Nat.cast_le (α := ℝ) |>.mpr v,
      Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) i]
  rw [ite_eq_right (not_or.mpr ⟨h,g⟩),Equiv.swap_apply_of_ne_of_ne h g,(c.unchanged hx h g).1]
  simp

end Cut

end Splice

end PD3
