module

public import PD3.GramGauge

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

variable {v w : R3} {S : Finset I} {b : I → R3} {G : Fin k → Fin k → ℝ}


open PD3.Normal

def size (G : Fin k → Fin k → ℝ) := ∑ i, ∑ j, |G i j|

theorem size_nn (G : Fin k → Fin k → ℝ) : 0 ≤ size G :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem size_bound (G : Fin k → Fin k → ℝ) (i j : Fin k) : |G i j| ≤ size G :=
  (single_le_sum (f := fun j => |G i j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun i => ∑ j, |G i j|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (mem_univ i))

def reference (s K : ℝ) (n : ℕ) (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) (ω : Ω) :=
  signal (theta 3 s) (isotropic K ζ) α β (shares s n ω k)

theorem reference_int (s K : ℝ) (n : ℕ) (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    Integrable (reference s K n ζ α β) (law 3 s) := by
  have h : Measurable (reference s K n ζ α β) := measurable_obs s n (fun cs _ _ =>
    signal (theta 3 s) (isotropic K ζ) α β (fun i => (entry cs i.val).card / V n))
  exact (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact signal_abs ..)

theorem reference_close (h : 0 < theta 3 s) (ω : Ω) (K : ℝ)
    (n r : ℕ) (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    |reference s K n ζ α β ω - empirical I s n r ζ α β ω| ≤
      sensitivity α (theta 3 s) (size (isotropic K ζ)) * |theta 3 s - Nm s n / V n| +
      amp k * xRead s n r (gaugeSum (I := I) K ζ) ω := by
  let H := signal (Nm s n / V n) (isotropic K ζ) α β (shares s n ω k)
  have nn (i : Fin k) : 0 ≤ shares s n ω k i := share_nonneg ..
  refine (abs_sub_le _ H _).trans (add_le_add ?_ ?_)
  · exact signal_close h le_rfl (abs_nonneg _) nn nn le_rfl
      (fun i => by rw [sub_self,abs_zero]; exact abs_nonneg _)
      (size_bound _) (size_nn _) α β
  rw [abs_sub_comm]
  have d := abs_mean (batch I (Point 3 n)) fun y =>
    gauge_matrix nn (Nm s n / V n) K ζ α β (liveSet s n ω r y)
      (Marks.order (physical s n ω) y) (xLength s n ω y) (xVector s n ω y)
  rw [Law.sub,Law.const,Law.const_mul] at d
  exact d

theorem reference_bound (h : 0 < theta 3 s) (K : ℝ)
    (n r : ℕ) (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    |(∫ ω, reference s K n ζ α β ω ∂law 3 s) -
      ∫ ω, empirical I s n r ζ α β ω ∂law 3 s| ≤
        sensitivity α (theta 3 s) (size (isotropic K ζ)) * |theta 3 s - Nm s n / V n| +
        amp k * avg s n r (gaugeSum (I := I) K ζ) := by
  have p := reference_int s K n ζ α β
  have q := empirical_int I s n r ζ α β
  have d := (gauge_read (I := I) s K n r ζ).1.const_mul (amp k)
  have t := (integrable_const (μ := law 3 s)
    (sensitivity α (theta 3 s) (size (isotropic K ζ)) * |theta 3 s - Nm s n / V n|))
  have v := integral_mono (p.sub q).abs (t.add d) (fun ω =>
    reference_close h ω K n r ζ α β)
  simp only [Pi.add_apply,Pi.sub_apply,integral_add t d,integral_const,
    probReal_univ,one_smul,integral_const_mul] at v
  rw [← integral_sub p q]
  exact (abs_integral_le_integral_abs ..).trans v


theorem reference_limit (h : 0 < theta 3 s) (v : MassLimit s)
    (g : ∀ i j, Calibrated s K R (ζ i) (ζ j)) (α : Fin k → ℝ) (β : ℝ) :
    ∀ᶠ q in atTop, Tendsto (fun n =>
      (∫ ω, reference s K n ζ α β ω ∂law 3 s) -
      ∫ ω, empirical (Fin (logRank q n)) s n (R n) ζ α β ω ∂law 3 s) atTop (𝓝 0) := by
  unfold MassLimit at v
  filter_upwards [gauge_limit g] with q t
  have p := (((tendsto_const_nhds (x := theta 3 s)).sub v).abs.const_mul
      (sensitivity α (theta 3 s) (size (isotropic K ζ)))).add (t.const_mul (amp k))
  simp only [sub_self,abs_zero,mul_zero,add_zero] at p
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ p
  intro n
  rw [Real.norm_eq_abs]
  exact reference_bound h K n (R n) ζ α β

theorem phase_limit (h : 0 < theta 3 s) (v : MassLimit s) (d : Ranked s)
    (w : MixtureLaw s R) (hK : 0 ≤ K) (g : ∀ i j, Calibrated s K R (ζ i) (ζ j))
    (α : Fin k → ℝ) (β : ℝ) :
    Tendsto (fun n => ∫ ω, observed s n ζ α β ω ∂law 3 s) atTop
      (𝓝 (∫ z, terminalTest (theta 3 s) K ζ α β z ∂target)) := by
  obtain ⟨q,p,t⟩ := ((w k ζ α β).and (reference_limit h v g α β)).exists
  have a := (p.sub t).add (expected_signal d h hK ζ α β)
  simpa only [reference,sub_sub_sub_cancel_right,sub_add_cancel,zero_add,sub_zero] using a

theorem GramLimit.ends (g : GramLimit s K R) (h : 0 < theta 3 s) (v : MassLimit s)
    (d : Ranked s) (w : MixtureLaw s R) (hK : 0 ≤ K) : RankedEnds s K :=
  (end_iff s K).mpr (fun _ ζ => phase_limit (ζ := ζ) h v d w hK fun i j => g (ζ i) (ζ j))


end Blocks

end PD3
