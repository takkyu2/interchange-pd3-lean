module

public import PD3.InitialRates

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
variable {f g h : ℕ → ℝ}
open Toth34.Grid Canopy MarkedCurrent
variable {B W n r k : ℕ} {s t d : ℝ}

/-- The cutting radius leaves a whole power of the side available
to absorb a bounded number of initial short arcs. -/
theorem gap_room (b : 100000 ≤ B) (w : 20 ≤ W) (a : Levels) :
    subSide (fun n => 2*localCut B W n + 1) := by
  refine ⟨2,by decide,?_⟩
  filter_upwards [level_ok b a,(span_top (B := B) (by omega) (W := W) (by omega)).eventually
    (eventually_ge_atTop 3)] with n g h
  have u : 2*localCut B W n + 1 ≤ (span B W n)^10 := by
    have z : 1 ≤ localCut B W n := Nat.one_le_pow 9 _ (by omega)
    have q := Nat.mul_le_mul_right (localCut B W n) h
    rw [pow_succ']
    unfold localCut at *
    omega
  have e := Nat.pow_le_pow_left u 2
  rw [← pow_mul] at e
  rw [_root_.sq (side n)]
  exact Nat.mul_le_mul_right _ (e.trans (fit_span g.1 w))

theorem gap_fits (b : 100000 ≤ B) (p : 0 < k) (w : 20*k ≤ W)
    (a : Levels) (r : ℕ) :
    ∀ᶠ n in atTop, ∀ M : ℕ, M^k * side n ≤ volumeN n ^ k →
      (M:ℝ) * boxSize B r (depth B W n) ≤ V n/2 ∧
      (M:ℝ) * capacity a (depth B W n) ≤ V n/2 := by
  have v : 10 ≤ W := by omega
  have st : Tendsto (fun n => (span B W n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (span_top (by omega) (by omega))
  filter_upwards [level_ok b a,fit_reach b v a r,st.eventually (eventually_ge_atTop (multiplier a)),
    (span_top (B := B) (by omega) (W := W) (by omega)).eventually
      (eventually_ge_atTop 2)] with n g e d z
  intro M l
  have pay : M * (span B W n)^10 ≤ volumeN n := by
    apply le_of_pow_le_pow_left₀ p.ne' (Nat.zero_le _)
    rw [mul_pow,← pow_mul]
    exact (Nat.mul_le_mul_left _ (fit_span g.1 (by omega : 10*k ≤ W))).trans l
  have x : (M:ℝ) * (span B W n:ℝ)^10 ≤ V n := by unfold V; exact_mod_cast pay
  have y : (2:ℝ) ≤ span B W n := by exact_mod_cast z
  have c : (M:ℝ) * (span B W n:ℝ)^9 ≤ V n/2 := by
    rw [pow_succ,← mul_assoc] at x
    linarith only [(mul_le_mul_of_nonneg_left y (by positivity :
      0 ≤ (M:ℝ) * (span B W n:ℝ)^9)).trans x]
  refine ⟨(mul_le_mul_of_nonneg_left (by exact_mod_cast e.2.1 :
    (boxSize B r (depth B W n):ℝ) ≤ (span B W n:ℝ)^9) (Nat.cast_nonneg _)).trans c,?_⟩
  have h : capacity a (depth B W n) ≤ (span B W n:ℝ)^2 := by
    rw [capacity,pow_two]
    exact mul_le_mul d (MarkedCurrent.slow_le (by omega : 1 < B)
      (by omega : 0 < W) n 1).2 (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left (h.trans
    (pow_le_pow_right₀ (by linarith) (by decide))) (Nat.cast_nonneg _)).trans c

end Gap.Wind

end PD3
