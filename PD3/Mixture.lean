module

public import PD3.Signal

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks Gap Gap.Wind Pulse VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {s u η : ℝ} {n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}
open Separation
variable {A : ℝ}
open Real
variable {β : ℝ} {α : Fin k → ℝ}

open Stein
variable {a B K : ℝ}

def shares (s : ℝ) (n : ℕ) (ω : Ω) (k : ℕ) (i : Fin k) := share s n ω i.val

def mixture (μ : ℝ) (p : Fin k → ℝ) (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) : Test I :=
  fun S _ _ b => signal μ (matrix S (project ζ b)) α β p

def empirical (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) (ζ : Fin k → R3)
    (α : Fin k → ℝ) (β : ℝ) (ω : Ω) :=
  xRead s n r (mixture (I := I) (Nm s n / V n) (shares s n ω k) ζ α β) ω

variable (I) in
theorem empirical_int (s : ℝ) (n r : ℕ) (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    Integrable (empirical I s n r ζ α β) (law 3 s) := by
  have a : Measurable (empirical I s n r ζ α β) := measurable_obs s n (fun cs σ =>
    readState r (mixture (I := I) (Nm s n / V n)
      (fun i => ((entry cs i.val).card:ℝ) / V n) ζ α β) (restrictBox n σ))
  refine (integrable_const (1:ℝ)).mono' a.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,empirical]
  exact xRead_bound (fun _ _ _ _ => signal_abs ..) s n r ω

theorem price_signal [Nonempty I] {y : I → Point 3 n} (p : resolved s n r k η ω y)
    (d : 0 < a) (e : a ≤ Nm s n / V n) (t : 0 < B)
    (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    |view s n r (mixture (Nm s n / V n) (shares s n ω k) ζ α β) ω y -
      view s n r (predicted ζ α β) ω y| ≤
      sensitivity α a (radius ζ ^ 2 * B) * samplingError s n r ω y +
      (2/B) * view s n r (vecEnergy I) ω y := by
  let S := liveSet s n ω r y
  let b := xVector s n ω y
  rw [view,mixture,view,predicted,forecast_signal]
  have v : view s n r (vecEnergy I) ω y = mass2 S b := rfl
  rw [v]
  by_cases f : mass2 S b ≤ B
  · have g := (sampling_good (p.2.2.trans_le (min_le_left ..))).2
    rw [abs_sub_comm] at g
    exact (signal_close d e sampling_nn (fun i => share_nonneg s n ω i.val)
      (fraction_nn S _ _) g (fun i => (abs_sub_comm ..).trans_le (p.fractions_close i))
      (fun i j => (matrix_bound S ζ b i j).trans (mul_le_mul_of_nonneg_left f (sq_nonneg _)))
      (by positivity) α β).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (mass2_nn ..)))
  refine (abs_sub ..).trans ((add_le_add (signal_abs ..) (signal_abs ..)).trans ?_)
  refine le_add_of_nonneg_of_le (mul_nonneg (sensitivity_nn α d (by positivity)) sampling_nn) ?_
  rw [show (1:ℝ)+1 = 2 by norm_num]
  exact (div_mul_cancel₀ 2 t.ne').symm.le.trans (mul_le_mul_of_nonneg_left
    (le_of_not_ge f) (by positivity))


theorem mixture_price [Nonempty I] (hs : 0 < s) (hη : 0 < η) (j : (r:ℝ)/V n ≤ η)
    (d : 0 < a) (e : a ≤ Nm s n / V n) (t : 0 < B)
    (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    |(∫ ω, empirical I s n r ζ α β ω ∂law 3 s) - avg s n r (predicted (I := I) ζ α β)| ≤
      2 * (∫ ω, crowd s k η n ω ∂law 3 s) +
      (sensitivity α a (radius ζ ^ 2 * B) + 2 / min 1 η) *
        (∫ ω, Marks.budget I s n r ω ∂law 3 s) + (2/B)*avg s n r (vecEnergy I) := by
  let g (ω : Ω) (y : I → Point 3 n) :=
    view s n r (mixture (Nm s n / V n) (shares s n ω k) ζ α β) ω y -
      view s n r (predicted ζ α β) ω y
  let w (ω : Ω) (y : I → Point 3 n) := (2/B) * view s n r (vecEnergy I) ω y
  have gw (ω : Ω) (y : I → Point 3 n) : |g ω y| ≤ 2 := by
    refine (abs_sub ..).trans ?_
    exact (add_le_add (signal_abs ..) (forecast_le ..)).trans_eq (by norm_num)
  have nn (ω : Ω) (y : I → Point 3 n) : 0 ≤ w ω y :=
    mul_nonneg (by positivity) (mass2_nn (liveSet s n ω r y) (xVector s n ω y))
  have q : drawMean I n g = fun ω =>
      empirical I s n r ζ α β ω - xRead s n r (predicted (I := I) ζ α β) ω := by
    funext ω; simp only [drawMean,g,Law.sub]; rfl
  have u : drawMean I n w = fun ω => (2/B)*xRead s n r (vecEnergy I) ω := by
    funext ω; simp only [drawMean,w,Law.const_mul]; rfl
  have y := empirical_int I s n r ζ α β
  have z := xRead_int (predicted_small (I := I) ζ α β) s n r
  have v := resolve_integral (s := s) (k := k) hη j
    (sensitivity_nn α d (show 0 ≤ radius ζ ^ 2 * B by positivity)) gw nn
    (fun _ _ h => price_signal h d e t ζ α β) (by rw [q]; exact y.sub z)
    (by rw [u]; exact (axis_int I hs n r).1.const_mul _)
  rw [q,u,integral_sub y z,integral_const_mul] at v
  exact v


end Blocks

end PD3
