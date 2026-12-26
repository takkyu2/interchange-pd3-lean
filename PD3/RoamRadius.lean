module

public import PD3.PhysicalRoam
public import PD3.InitialRates
public import PD3.HighScatter

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap.Wind
open Slots Canopy Probe.Layout

set_option synthInstance.maxSize 512
variable {s δ u low : ℝ} {n B J k i t d M : ℕ}

/-- Choose the ray length from the time budget. If it is constrained by
the side length, use the excursion estimate instead of the trivial bound. -/
theorem roam_radius {r : ℕ} (h : 0 < r) (a : 64*(r:ℝ) ≤ sideR n)
    (m : 0 < M) (b : (M:ℝ)*(64*r) ≤ V n) :
    ∃ d : ℕ, r ≤ d ∧ 64*(d:ℝ) ≤ sideR n ∧ (M:ℝ)*((2*d+1:ℕ):ℝ) ≤ V n/16 ∧
      ∀ p Q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ Q → sideR n ^ 2 * p ≤ M*Q →
        V n * p ≤ d * (128*M*(1+Q)) := by
  let H := min (sideR n/64) (V n/(64*M))
  let d := ⌊H⌋₊
  have c : (r:ℝ) ≤ H := le_min (by linarith)
    ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have dp : r ≤ d := Nat.le_floor c
  have z : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr (h.trans_le dp)
  have l : (d:ℝ) ≤ H := Nat.floor_le ((Nat.cast_nonneg _).trans c)
  have y : 64*(d:ℝ) ≤ sideR n := by linarith only [l.trans (min_le_left ..)]
  have t := (le_div_iff₀ (by positivity : 0 < 64*(M:ℝ))).mp (l.trans (min_le_right ..))
  refine ⟨d,dp,y,?_,?_⟩
  · push_cast
    linarith only [t,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) M)]
  intro p Q p₀ p₁ q₀ v
  have u : H ≤ 2*d := by
    have : H < (d:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  rcases min_le_iff.mp u with w|w
  · have g : sideR n ≤ d * (128:ℝ) := by linarith
    rw [vol_cube,pow_succ,mul_right_comm]
    have k := sideR_pos n
    calc
      _ ≤ (sideR n)^2 * p * (d * 128) := by
        gcongr
      _ ≤ (M * Q) * (d * 128) := by gcongr
      _ ≤ _ := by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (Nat.cast_nonneg (α := ℝ) d)]
  have z' := (div_le_iff₀ (by positivity : 0 < 64*(M:ℝ))).mp w
  exact (mul_le_of_le_one_right (V_pos n).le p₁).trans (by
    linarith only [z',mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) M)
      (Nat.cast_nonneg (α := ℝ) d)) q₀])


theorem scale_roam {p P Q A e : ℝ} (m : 0 < M) (z : 0 < d) (a : 0 ≤ A)
    (h : P ≤ 4 * ((8*A/d) * p + e))
    (b : V n * p ≤ d * (128*M*(1+Q))) :
    V n * P ≤ (M:ℝ) * (4096*A*(1+Q) + 4*|V n * e|) := by
  have pos : 0 < (d:ℝ) := by positivity
  have i : V n * (8*A/d * p) ≤ M * (1024*A*(1+Q)) := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ pos]
    linarith only [mul_le_mul_of_nonneg_left b a]
  have r := (le_abs_self (V n*e)).trans
    (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr m : (1:ℝ) ≤ M))
  linarith only [mul_le_mul_of_nonneg_left h (V_pos n).le,i,r]

def tax (B j : ℕ) (s δ u : ℝ) (n : ℕ) :=
  depthCost B (B^j) (side n) (testLevel n) ((u^104)^2) +
    badFlags (V n) s δ (thinning n)

theorem tax_small (B j : ℕ) (h : 0 < s) (p : 0 < δ) (u : ℝ) :
    Polylog (fun n => V n * tax B j s δ u n) := by
  have z := ((rapid_at_test_level B (B^j) ((u^104)^2)).prod mod_volume).small
  have a := (((rapid_marks p).prod ((mod_const 8).mul mod_volume)).prod mod_volume).small
  have b := (((rapid_marks (by positivity : 0 < 32*s)).prod mod_volume).prod mod_volume).small
  simpa only [tax,badFlags,mul_add] using z.add (a.add b)


end Gap.Wind

end PD3
