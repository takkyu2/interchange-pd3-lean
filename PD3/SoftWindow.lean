module

public import PD3.WeightLimit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

def hard (a b t : ℝ) := if t ∈ Set.Icc a b then (1:ℝ) else 0

def soft (δ a b t : ℝ) :=
  max 0 (min 1 (min ((t-a)/δ+1) ((b-t)/δ+1)))

theorem soft_cont (δ a b : ℝ) : Continuous (soft δ a b) := by unfold soft; fun_prop

theorem soft_unit (δ a b t : ℝ) : soft δ a b t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem hard_unit (a b t : ℝ) : hard a b t ∈ Set.Icc (0:ℝ) 1 := by
  unfold hard
  split <;> simp

theorem hard_le_soft {δ : ℝ} (hδ : 0 < δ) (a b t : ℝ) : hard a b t ≤ soft δ a b t := by
  unfold hard
  split
  next h =>
    refine le_max_of_le_right (le_min le_rfl (le_min ?_ ?_))
    · exact le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr h.1) hδ.le)
    exact le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr h.2) hδ.le)
  next => exact (soft_unit ..).1

theorem soft_le_hard {δ : ℝ} (hδ : 0 < δ) (a b t : ℝ) :
    soft δ a b t ≤ hard (a-δ) (b+δ) t := by
  unfold hard
  split
  next => exact (soft_unit ..).2
  next h =>
    apply max_le le_rfl
    apply min_le_of_right_le
    simp only [Set.mem_Icc,not_and_or,not_le] at h
    rcases h with h|h
    · exact min_le_of_left_le (by
        rw [← le_sub_iff_add_le,div_le_iff₀ hδ]
        linarith)
    exact min_le_of_right_le (by
      rw [← le_sub_iff_add_le,div_le_iff₀ hδ]
      linarith)

theorem hard_mono {a b c d : ℝ} (ha : c ≤ a) (hb : b ≤ d) (t : ℝ) :
    hard a b t ≤ hard c d t := by
  by_cases h : t ∈ Set.Icc a b
  · simp [hard,h,Set.Icc_subset_Icc ha hb h]
  rw [hard,ite_eq_right h]
  exact (hard_unit ..).1

theorem intensity_mono {K θ : ℝ} (hK : 0 ≤ K) {f g : ℝ → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (mg : Measurable g) (h : ∀ x, f x ≤ g x) :
    intensity θ K f ≤ intensity θ K g := by
  unfold intensity
  refine mul_le_mul_of_nonneg_left
    (integral_mono_of_nonneg (Eventually.of_forall fun t => mul_nonneg
      (sub_nonneg.mpr t.property.2) (hf _).1) (unit_integrable (by fun_prop)
        (fun t => bounded_mul (bounded_one_sub t.property) (hg _))) ?_) hK
  exact Eventually.of_forall fun t => mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr t.property.2)

theorem intensity_hard {θ a b : ℝ} (hθ : 0 < θ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (K : ℝ) : intensity θ K (fun x => hard a b (x/θ)) = K * windowFactor a b := by
  rw [← uniform_band ha hab hb]
  simp only [intensity,mul_div_cancel_left₀ _ hθ.ne',hard,band]

theorem tilt_mono (s : ℝ) (n : ℕ) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) (ω : Ω) :
    tilt s n f ω ≤ tilt s n g ω :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (energy_nonneg ..)

theorem window_as_tilt (s a b : ℝ) (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    window s a b n = tilt s n
      (fun x => hard (a*(Nm s n / V n / θ)) (b*(Nm s n / V n / θ)) (x/θ)) := by
  ext ω
  rw [window,tilt,sum_filter]
  refine sum_congr rfl fun C _ => ?_
  have hi := Nm_pos s n
  have hv := V_pos n
  have e (c : ℝ) : c * (Nm s n / V n / θ) = ((c * Nm s n) / V n) / θ := by ring
  rw [hard,e,e,mul_ite,mul_one,mul_zero]
  simp only [Set.mem_Icc,le_div_iff₀ hi,div_le_iff₀ hi,
    div_le_div_iff_of_pos_right hθ,div_le_div_iff_of_pos_right hv]

theorem intensity_sandwich {K θ δ a b : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ) (hd : 0 < δ)
    (ha : 0 ≤ a-δ) (hab : a ≤ b) (hb : b+δ ≤ 1) :
    intensity θ K (fun x => soft δ a b (x/θ)) ∈
      Set.Icc (K*windowFactor a b) (K*windowFactor (a-δ) (b+δ)) := by
  rw [← intensity_hard hθ (by linarith) hab (by linarith),
    ← intensity_hard hθ ha (by linarith) hb]
  refine ⟨intensity_mono hK (fun _ => hard_unit ..) (fun _ => soft_unit ..)
    ((soft_cont ..).comp (continuous_id'.div_const θ)).measurable
    (fun _ => hard_le_soft hd ..), intensity_mono hK (fun _ => soft_unit ..)
    (fun _ => hard_unit ..) ?_ (fun _ => soft_le_hard hd ..)⟩
  exact Measurable.ite (measurableSet_Icc.preimage (measurable_id'.div_const θ))
    measurable_const measurable_const

end PD3
