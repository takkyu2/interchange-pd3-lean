module

public import PD3.ThresholdShift

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind
variable {k j q n : ℕ} {t u v d a b η H L x y : ℝ} {P : ℝ → Prop}

def expected (s : ℝ) (n : ℕ) (f : ℝ → ℝ) :=
  ∫ ω, weighted s n f ω ∂law 3 s

def totalWind (s : ℝ) (n : ℕ) := ∫ ω, Phi s n ω ∂law 3 s

def firstWind (s : ℝ) (n : ℕ) := expected s n id

def discrepancy (s : ℝ) (n : ℕ) (t : ℝ) (P : ℝ → Prop) :=
  expected s n (fun x => ind (P x)) - massTerm t * totalWind s n - firstTerm t * firstWind s n

theorem weighted_threshold (s : ℝ) (n : ℕ) (ω : Ω) :
    weighted s n (thresholdPay η d t P) ω =
      d/envelope η * (weighted s n (fun x => ind (P x)) ω -
        massTerm t * Phi s n ω - firstTerm t * weighted s n id ω) := by
  unfold weighted thresholdPay Phi
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun C _ => by simp only [id]; ring

theorem mean_threshold {s : ℝ} (hs : 0 < s) (n : ℕ) :
    expected s n (thresholdPay η d t P) = d/envelope η * discrepancy s n t P := by
  unfold expected
  simp only [weighted_threshold]
  rw [integral_const_mul,integral_sub _ ((weighted_int hs n id).const_mul _),
    integral_sub (weighted_int hs n _) ((Phi_integrable hs n).const_mul _),
    integral_const_mul,integral_const_mul]
  · rfl
  exact (weighted_int hs n _).sub ((Phi_integrable hs n).const_mul _)

theorem threshold_side {s : ℝ} (hs : 0 < s) (p : 0 < η) (g : Transfers s η)
    (m : Polylog (totalWind s)) (a : 0 < t) (b : t < 1) (q : InitialTest P t)
    (e : polarity d) (f : ℕ → ℝ) (z : Polylog f) (ε : ℝ) (u : 0 < ε) :
    ∀ᶠ n in atTop, d * (|f n| * discrepancy s n t P) < ε := by
  obtain ⟨D,r,y,l,h⟩ := choose_width (z.abs.mul m)
  have H : 0 < envelope η := by linarith only [envelope_ge p]
  have B : Tendsto (fun n => (|f n| * ∫ ω, Phi s n ω ∂law 3 s)*(10*(1/D n)))
      atTop (𝓝 0) := by
    have w := h.const_mul 10
    rw [mul_zero] at w
    exact w.congr (fun n => by unfold totalWind; ring)
  have j := (l.const_mul d).const_add t
  rw [mul_zero,add_zero] at j
  have w : ∀ᶠ n in atTop, t+d*(1/D n) ∈ Set.Icc (0:ℝ) 1 :=
    j.eventually (Icc_mem_nhds a b)
  have M := g (fun _ => thresholdPay η d t P)
    (fun n => stepWeight (envelope η) d (t+d*(1/D n))) _ _ _ z.abs
    (Eventually.of_forall fun _ => abs_nonneg _) (y.add (slow_const 40)) B
    (w.mono fun n v => ⟨by have := r n; positivity,by have := r n; positivity,
      threshold_upper p ⟨a.le,b.le⟩ (r n) e q v,
      step_negative v e.unit.le H⟩) (ε / envelope η) (by positivity)
  filter_upwards [M] with n G
  change |f n| * expected s n (thresholdPay η d t P) < _ at G
  rw [mean_threshold hs] at G
  apply (div_lt_div_iff_of_pos_right H).mp
  exact lt_of_eq_of_lt (by ring) G

theorem cumulative :
    ∀ᶠ s : ℝ in atTop, ∀ t : ℝ, 0 < t → t < 1 → ∀ P, InitialTest P t →
      LogNegligible (fun n => discrepancy s n t P) := by
  filter_upwards [eventually_gt_atTop 0,transfer,winding_slow] with s hs z v
  obtain ⟨η,p,g⟩ := z
  have m := v 1
  simp only [pow_one] at m
  intro t a b P q f y
  have u {d : ℝ} := threshold_side (d := d) hs p g m a b q
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [u (d := 1) (Or.inl rfl) f y ε e,
    u (d := -1) (Or.inr rfl) f y ε e] with n A B
  rw [Real.dist_eq,sub_zero,abs_mul,← abs_of_nonneg (abs_nonneg (f n)),← abs_mul,abs_lt]
  constructor <;> linarith

theorem initial_difference {s : ℝ} (hs : 0 < s) (h : a ≤ b) (n : ℕ) :
    expected s n (fun x => ind (x ≤ b)) - expected s n (fun x => ind (x < a)) =
      ∫ ω, window s a b n ω ∂law 3 s := by
  unfold expected
  rw [← integral_sub (weighted_int hs n _) (weighted_int hs n _)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [weighted,← sum_sub_distrib,window,sum_filter]
  refine sum_congr rfl fun C _ => ?_
  set x := (C.card:ℝ) / Nm s n
  by_cases e : x < a
  · simp [e,e.le.trans h,not_le.mpr e,Set.mem_Icc]
  simp [e,not_lt.mp e,Set.mem_Icc,ind,ite_mul]

theorem threshold_atom :
    ∀ᶠ s : ℝ in atTop, ∀ t : ℝ, 0 < t → t < 1 →
      LogNegligible (fun n => ∫ ω, window s t t n ω ∂law 3 s) := by
  filter_upwards [cumulative,eventually_gt_atTop 0] with s h hs
  intro t a b
  have u := h t a b (fun x => x ≤ t) ⟨fun _ l => l.le,fun _ l => l⟩
  have v := h t a b (fun x => x < t) ⟨fun _ l => l,fun _ l => l.le⟩
  refine (u.sub v).congr (Eventually.of_forall fun n => ?_)
  rw [discrepancy,discrepancy,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  exact initial_difference hs (le_refl t) n

end Marks

end PD3
