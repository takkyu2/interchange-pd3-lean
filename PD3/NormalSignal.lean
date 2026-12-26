module

public import PD3.PathPhase

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Normal
open ProbabilityTheory Blocks
variable {J : Type} [Fintype J] {k n : ℕ} {K θ s : ℝ} {p : ℕ → ℝ}

open scoped BoundedContinuousFunction
variable {ζ : Fin k → R3} {α : Fin k → ℝ} {β : ℝ}

def terminalTest (θ K : ℝ) (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ)
    (z : Sticks × Noise) :=
  Real.cos ((∑ i, scalar (ζ i) (bridge K (pd z.1) z.2 i.val 1)) +
    phase α β (fun i => θ * pd z.1 i.val))

theorem terminal_test_int (θ K : ℝ) (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    Integrable (terminalTest θ K ζ α β) target := by
  have a : Measurable (terminalTest θ K ζ α β) := by
    unfold terminalTest scalar phase
    refine Measurable.cos (Measurable.add (Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun d _ =>
        measurable_const.mul (scalar_measurable K i.val 1 d)) ?_)
    exact measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.mul (measurable_const.mul ((measurable_pd_eval i.val).comp measurable_fst)))
  exact (integrable_const (1:ℝ)).mono' a.aestronglyMeasurable (ae_of_all _ fun z =>
    by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

theorem prefix_unit (x : ∀ i, 0 ≤ p i) (y : HasSum p 1) (k : ℕ) :
    ∑ i : Fin k, p i.val ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact (y.summable.sum_le_tsum _ (fun i _ => x i)).trans_eq y.tsum_eq

theorem limit_profile (t : 0 < θ) (x : ∀ i, 0 ≤ p i) (y : HasSum p 1) (k : ℕ) :
    profile θ (fun i : Fin k => θ * p i.val) = (fun i => p i.val) := by
  have a := mul_le_mul_of_nonneg_left (prefix_unit x y k) t.le
  rw [mul_one,mul_sum] at a
  funext i
  rw [profile,scale,max_eq_left a,mul_div_cancel_left₀ _ t.ne']

theorem target_signal (t : 0 < θ) (hK : 0 ≤ K)
    (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    (∫ z, terminalTest θ K ζ α β z ∂target) =
      ∫ v, signal θ (isotropic K ζ) α β (fun i => θ * pd v i.val) ∂sticks := by
  rw [target,integral_prod _ (terminal_test_int ..)]
  refine integral_congr_ae (pd_mass.mono fun v y => ?_)
  have u := isotropic_positive hK (fun i => pd_nonneg v i.val) (prefix_unit (pd_nonneg v) y k) ζ
  dsimp only
  rw [Blocks.signal,Stein.damp,limit_profile t (pd_nonneg v) y,max_eq_left u]
  unfold terminalTest
  exact end_projection hK (pd_nonneg v) y ζ (phase α β (fun i => θ * pd v i.val))

def bounded {E : Type*} [TopologicalSpace E] (f : E → ℝ) (a : Continuous f)
    (b : ∀ x, |f x| ≤ 1) : E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f,a⟩ 2 fun x y => by
    rw [Real.dist_eq]
    exact (abs_sub ..).trans ((add_le_add (b x) (b y)).trans_eq (by norm_num))

theorem expected_signal (v : Ranked s) (t : 0 < theta 3 s) (hK : 0 ≤ K)
    (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    Tendsto (fun n => ∫ ω, signal (theta 3 s) (isotropic K ζ) α β (shares s n ω k) ∂law 3 s)
      atTop (𝓝 (∫ z, terminalTest (theta 3 s) K ζ α β z ∂target)) := by
  rw [target_signal t hK]
  exact v k (bounded _ (signal_continuous t (isotropic K ζ) α β)
    (fun _ => signal_abs ..))

end Normal

end PD3
