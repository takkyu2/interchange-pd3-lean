module

public import PD3.TierRate

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real Toth34.Grid
namespace Gap.Wind
open Canopy
variable {f g : ℕ → ℝ} {B W k n r : ℕ} {s d : ℝ}

theorem tier_counts (B r k : ℕ) (a : Levels) :
    ∃ ℓ : ℕ, ∀ᶠ n in atTop, ∀ M : ℕ, M * (logSide n)^ℓ ≤ V n →
      (M:ℝ) * boxSize B r (tier k n) ≤ V n/2 ∧
      (M:ℝ) * capacity a (tier k n) ≤ V n/2 := by
  obtain ⟨ℓ,y⟩ := (slow_const 2).mul ((tier_size B r k).add (tier_load k a))
  refine ⟨ℓ,?_⟩
  filter_upwards [y] with n hn
  intro M h
  have s := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn.2)
    (Nat.cast_nonneg (α := ℝ) M)).trans h
  have c := (mult_bounds a (tier k n)).2.2.1
  have d := a.N_pos.trans_le c
  constructor
  · linarith only [s,mul_nonneg (Nat.cast_nonneg (α := ℝ) M) d.le]
  linarith only [s,mul_nonneg (Nat.cast_nonneg (α := ℝ) M)
    (Nat.cast_nonneg (α := ℝ) (boxSize B r (tier k n)))]

theorem subSide_slow {u : ℕ → ℕ} (z : Polylog (fun n => (u n:ℝ))) :
    subSide (fun n => 2*u n+1) := by
  have h := (((slow_const 2).mul z).add (slow_const 1)).pow 2
  refine ⟨2,by decide,?_⟩
  filter_upwards [h.lt_side] with n hn
  have u₀ : (2*u n+1)^2 ≤ side n := by
    unfold sideR at hn
    exact_mod_cast ((le_abs_self _).trans hn.le)
  rw [_root_.sq (side n)]
  exact Nat.mul_le_mul_right _ u₀

end Gap.Wind

end PD3
