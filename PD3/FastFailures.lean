module

public import PD3.TuneSpan

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
open Toth34.Grid Canopy Probe Probe.Layout
variable {B m n : ℕ} {s δ : ℝ}

theorem rapid_half : Rapid (fun n => (1/2:ℝ)^(2^testLevel n)) := by
  have k := rapid_log_square (log_pos (by norm_num : (1:ℝ) < 2))
    (Eventually.of_forall tests_lower)
  have e (n : ℕ) : exp (-(log 2 * tests n)) = (1/2:ℝ)^(2^testLevel n) := by
    rw [exp_neg,mul_comm,show tests n = ((2^testLevel n:ℕ):ℝ) by simp [tests],
      exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),one_div,inv_pow]
  simpa only [e] using k

theorem rapid_marks (h : 0 < δ) : Rapid (fun n => exp (-(δ/thinning n)/2)) := by
  have k := rapid_log_square (half_pos h) (Eventually.of_forall tests_lower)
  have e (n) : -(δ/thinning n)/2 = -(δ/2 * tests n) := by rw [thinning,one_div,div_inv_eq_mul]; ring
  simpa only [e] using k

theorem bound_reach (B R : ℕ) : Moderate (fun n => (reachBound B R (side n):ℝ)) := by
  simp only [reachBound,Nat.cast_add,Nat.cast_mul]
  exact (mod_side.add (mod_side.mul (mod_const _))).add ((mod_const _).mul mod_side)

theorem rapid_cloud (B R : ℕ) :
    Rapid (fun n => 2 * depthCost B R (side n) (testLevel n) 1) := by
  have a := (mod_const 2).mul ((mod_side.pow 3).add
    ((((mod_const 2).mul (bound_reach B R)).add (mod_const 1)).pow 3))
  simpa only [depthCost,one_mul,mul_assoc,sideR] using rapid_half.prod a

theorem Rapid.right {f g : ℕ → ℝ} (h : Rapid f) (e : Moderate g) :
    Rapid (fun n => f n * g n) := by
  simpa only [mul_comm] using h.prod e

theorem marks_small (h : 0 < s) (p : 0 < δ) :
    Polylog (fun n => flagLoss (V n) s δ (thinning n)) := by
  have y := ((mod_const 2).mul (((active_small s).moderate.mul mod_volume).add mod_volume)).pow 2
  have a := (((rapid_marks p).prod ((mod_const 8).mul mod_volume)).right y).small
  have b := (((rapid_marks (by positivity : 0 < 32*s)).prod mod_volume).right y).small
  have u := (slow_const 12).mul ((a.add b).add ((slow_const 16).mul rapid_volume.small))
  simpa only [flagLoss,add_mul] using u

end Gap.Wind

end PD3
