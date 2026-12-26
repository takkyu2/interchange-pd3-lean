module

public import PD3.ResolVariance

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3



open Toth34 Toth34.Readers Toth34.Route
namespace Current
namespace Resol
open Damped
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {P A : Finset S} {x y z : S} {r t a b : ℝ}

variable (h : Grounded c p P) (m : 0 < r)
include h

theorem ceiling_rule (u : S → ℝ) (b : ∀ z ∈ P, u z ≤ 1)
    (e : ∀ z ∉ P, 1 < u z → u z ≤ transition c p u z) (z : S) :
    u z ≤ 1 := by
  let v := fun x => max 0 (u x - 1)
  have d (x) (k : x ∈ P) : v x = 0 := max_eq_left (sub_nonpos.mpr (b x k))
  have l (x) : v x * (v x - transition c p v x) ≤ 0 := by
    by_cases t : x ∈ P
    · rw [d x t,zero_mul]
    rcases le_or_gt (u x) 1 with i|i
    · rw [show v x = 0 from max_eq_left (sub_nonpos.mpr i),zero_mul]
    apply mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _)
    rw [sub_nonpos,show v x = u x-1 from max_eq_right (sub_nonneg.mpr i.le)]
    refine (sub_le_sub (e x t i) (le_refl 1)).trans ?_
    rw [transition,← (joint p).const 1,← Law.sub]
    exact (joint p).mono fun _ => le_max_right _ _
  have a : dissipation c p v = 0 := by
    refine le_antisymm ?_ (work_nonneg ..)
    rw [dissipation_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sum_nonpos fun x _ => l x)
  have g : v = 0 := by
    apply h.injective
    rw [map_zero]
    funext x
    by_cases k : x ∈ P
    · simp [operator,k,d x k]
    have f : transition c p v x = v x := ((joint p).congr_on
      fun _ j => dissipation_zero a j x).trans ((joint p).const _)
    simp [operator,k,f]
  exact sub_nonpos.mp ((le_max_right _ _).trans_eq (congrFun g z))

include m

theorem barrier (A : Finset S) (W : S → ℕ)
    (step : ∀ x w, 0 < (joint p).mass w →
      W x ≤ W (c.perm w x) + if x ∈ A then 1 else 0)
    (u : S → ℝ) (n : ∀ x, 0 ≤ u x) (b : ∀ x, u x ≤ 1)
    (d : ∀ x ∈ P, 0 < W x → u x = 0)
    (e : ∀ x ∉ P, 0 < W x →
      (1 + if x ∈ A then r else 0) * u x ≤ transition c p u x) (z : S) :
    (1+r)^(W z) * u z ≤ 1 := by
  refine ceiling_rule h (fun x => (1+r)^(W x) * u x) (fun x k => ?_) (fun x k j => ?_) z
  · rcases Nat.eq_zero_or_pos (W x) with l|l
    · simpa [l] using b x
    simp [d x k l]
  have a : 0 < W x := by
    by_contra! q
    rw [Nat.eq_zero_of_le_zero q,pow_zero,one_mul] at j
    exact j.not_ge (b x)
  have p₀ : 0 < (1 + if x ∈ A then r else 0) := by split <;> positivity
  rw [← mul_le_mul_iff_right₀ p₀,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (e x k a) (by positivity)).trans
  simp only [transition,← Law.const_mul]
  apply (joint p).mono_on
  intro w hw
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (n _)
  refine (pow_le_pow_right₀ (by linarith : 1 ≤ 1+r) (step x w hw)).trans_eq ?_
  split <;> simp [pow_succ,mul_comm]


theorem active_bound (q : z ∈ A) (x : S) : r * kernel c p P A r x z ≤ 1 :=
  (mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun z => kernel c p P A r x z) (fun _ _ => nonneg h m.le _ _ _) q)
    m.le).trans (row_mass h m.le A x)

theorem decay (q : z ∈ A) (W : S → ℕ) (k : W z = 0)
    (step : ∀ x w, 0 < (joint p).mass w →
      W x ≤ W (c.perm w x) + if x ∈ A then 1 else 0) (x : S) :
    (1+r)^(W x) * (r * kernel c p P A r x z) ≤ 1 := by
  refine barrier h m A W step (fun y => r * kernel c p P A r y z)
    (fun y => mul_nonneg m.le (nonneg h m.le _ _ _)) (active_bound h m q)
    (fun y j _ => by rw [boundary h m.le _ _ j,mul_zero]) (fun y j l => ?_) x
  have a := poisson h m.le A z j
  rw [ind_false (show y ≠ z by rintro rfl; omega)] at a
  unfold transition at *
  rw [Law.const_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by split_ifs at a ⊢ <;> linarith) m.le



variable {c' : Wiring S G} {p' : G → Law Bool} {P' A' : Finset S}

def agree (c : Wiring S G) (p : G → Law Bool) (P A : Finset S)
    (c' : Wiring S G) (p' : G → Law Bool) (P' A' : Finset S) (x : S) : Prop :=
  (x ∈ P ↔ x ∈ P') ∧ (x ∈ A ↔ x ∈ A') ∧
  ∀ u : S → ℝ, transition c p u x = transition c' p' u x

omit h m in
theorem abs_average {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) :
    |μ.E f| ≤ μ.E fun w => |f w| := by
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun w _ => by rw [abs_mul,abs_of_nonneg (μ.nonneg _)]

theorem compare (h' : Grounded c' p' P') (q : z ∈ A) (q' : z ∈ A')
    (W : S → ℕ) (step : ∀ x w, 0 < (joint p).mass w →
      W x ≤ W (c.perm w x) + if x ∈ A then 1 else 0)
    (k : ∀ y, 0 < W y → agree c p P A c' p' P' A' y) (x : S) :
    (1+r)^(W x) * (r * |kernel c p P A r x z - kernel c' p' P' A' r x z|) ≤ 1 := by
  let F := fun y => kernel c p P A r y z
  let H := fun y => kernel c' p' P' A' r y z
  refine barrier h m A W step (fun y => r * |F y - H y|) (fun _ => by positivity)
    (fun y => ?_) (fun y j l => ?_) (fun y j l => ?_) x
  · rw [← abs_of_pos m,← abs_mul,mul_sub,abs_le]
    unfold F H
    constructor <;> linarith only [active_bound h m q y,active_bound h' m q' y,
      mul_nonneg m.le (nonneg h m.le A y z),mul_nonneg m.le (nonneg h' m.le A' y z)]
  · rw [show F y = 0 from boundary h m.le _ _ j,
      show H y = 0 from boundary h' m.le _ _ ((k y l).1.mp j)]
    simp
  obtain ⟨s,d,g⟩ := k y l
  have a := poisson h m.le A z j
  have b := poisson h' m.le A' z (mt s.mpr j)
  have t : (1 + if y ∈ A then r else 0) * (F y - H y) =
      (joint p).E (fun w => F (c.perm w y) - H (c.perm w y)) := by
    rw [Law.sub]
    change _ = transition c p F y - transition c p H y
    rw [g H]
    simp only [d] at a ⊢
    unfold F H
    split_ifs at a b ⊢ <;> linarith
  unfold transition
  rw [Law.const_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ m.le
  have n : 0 ≤ (1 + if y ∈ A then r else 0) := by split <;> positivity
  rw [← abs_of_nonneg n,← abs_mul,t]
  exact abs_average _ _


end Resol
end Current

end PD3
