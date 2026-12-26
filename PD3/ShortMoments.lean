module

public import PD3.ShortLimit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace SmallCycles
open Gap.Wind
variable {s K a : ℝ} {M : ℕ → ℕ} {n t k : ℕ}

def fourth (s : ℝ) (n t : ℕ) (ω : Ω) : ℝ :=
  ∑ C ∈ (loops s n ω).filter (fun C => C.card ≤ t), energy s n ω C ^ 2

theorem fourth_nn (s : ℝ) (n t : ℕ) (ω : Ω) :
    0 ≤ fourth s n t ω := sum_nonneg fun _ _ => sq_nonneg _

theorem fourth_le (s : ℝ) (n t : ℕ) (ω : Ω) :
    fourth s n t ω ≤ shortEnergy s n t ω ^ 2 := by
  rw [pow_two]
  unfold fourth shortEnergy
  rw [sum_mul]
  apply sum_le_sum
  intro C hC
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := energy s n ω) (fun _ _ => energy_nonneg ..) hC)
    (energy_nonneg ..)

theorem fourth_int (hs : 0 < s) (n t : ℕ) :
    Integrable (fourth s n t) (law 3 s) := by
  have u : Measurable (fourth s n t) :=
    measurable_obs s n fun cs _ g => ∑ C ∈ cs.filter (fun C => C.card ≤ t),
      ((((∑ x ∈ C, g x) 0 : ℤ) : ℝ) ^ 2 / V n) ^ 2
  apply (part_moments hs n 2 (fun C => C.card ≤ t)).mono' u.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (fourth_nn ..)]
  exact fourth_le ..

theorem fourth_limit (hs : 0 < s) (c : Conclusions s K)
    (h : Tendsto (fun n => (M n:ℝ)/V n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, fourth s n (M n) ω ∂law 3 s) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (square hs c h)
    (fun n => integral_nonneg (fourth_nn s n (M n))) fun n =>
      integral_mono (fourth_int hs n (M n))
        (part_moments hs n 2 (fun C => C.card ≤ M n)) (fourth_le s n (M n))

theorem second_gap (hs : 0 < s) (c : Conclusions s K)
    (h : Tendsto (fun n => (M n:ℝ)/V n) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ ω, Phi s n ω ^ 2 ∂law 3 s) -
      ∫ ω, (Phi s n ω - shortEnergy s n (M n) ω) ^ 2 ∂law 3 s) atTop (𝓝 0) := by
  have l := ((mixed hs c h).const_mul 2).sub (square hs c h)
  rw [mul_zero,sub_zero] at l
  refine l.congr' (Eventually.of_forall fun n => ?_)
  have i := (mixed_int hs n (M n)).const_mul 2
  have j : Integrable (fun ω => shortEnergy s n (M n) ω ^ 2) (law 3 s) :=
    part_moments hs n 2 (fun C => C.card ≤ M n)
  have g : (fun ω => (Phi s n ω - shortEnergy s n (M n) ω) ^ 2) =
      (fun ω => Phi s n ω ^ 2 - (2 * (shortEnergy s n (M n) ω * Phi s n ω) -
        shortEnergy s n (M n) ω ^ 2)) := by funext; ring
  dsimp only
  have ij : Integrable (fun ω => 2 * (shortEnergy s n (M n) ω * Phi s n ω) -
      shortEnergy s n (M n) ω ^ 2) (law 3 s) := i.sub j
  rw [g,integral_sub (Phi_moments hs n 2) ij,integral_sub i j,integral_const_mul]
  ring

/-- Simultaneous control of the sum, all pairs (including cross terms with
large cycles), the diagonal fourth powers and the full second moment. -/
def Negligible (s : ℝ) (M : ℕ → ℕ) : Prop :=
  Tendsto (fun n => ∫ ω, shortEnergy s n (M n) ω ∂law 3 s) atTop (𝓝 0) ∧
  Tendsto (fun n => ∫ ω, shortEnergy s n (M n) ω ^ 2 ∂law 3 s) atTop (𝓝 0) ∧
  Tendsto (fun n => ∫ ω, shortEnergy s n (M n) ω * Phi s n ω ∂law 3 s) atTop (𝓝 0) ∧
  Tendsto (fun n => ∫ ω, fourth s n (M n) ω ∂law 3 s) atTop (𝓝 0) ∧
  Tendsto (fun n => (∫ ω, Phi s n ω ^ 2 ∂law 3 s) -
      ∫ ω, (Phi s n ω - shortEnergy s n (M n) ω) ^ 2 ∂law 3 s) atTop (𝓝 0)

theorem negligible (hs : 0 < s) (c : Conclusions s K)
    (h : Tendsto (fun n => (M n:ℝ)/V n) atTop (𝓝 0)) :
    Negligible s M :=
  ⟨mean hs c h, square hs c h, mixed hs c h, fourth_limit hs c h, second_gap hs c h⟩

theorem square_cutoff (hs : 0 < s) (c : Conclusions s K) : Negligible s PD3.square :=
  negligible hs c square_sublinear

end SmallCycles

end PD3
