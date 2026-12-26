module

public import PD3.Reflection
public import PD3.LatticeMoment
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

variable {s : ℝ}

theorem infiniteOrigin_meas (s : ℝ) : MeasurableSet (infiniteOrigin s) :=
  measurable_infinite s 0

theorem infiniteOrigin_mass (s : ℝ) : (law 3 s).real (infiniteOrigin s) = theta 3 s := rfl

theorem detection (hs : 0 < s) {t : ℕ → ℕ} (ht : subSide t) (hd : Tendsto t atTop atTop) :
    ∀ᵐ ω ∂law 3 s, ∀ᶠ n : ℕ in atTop, ω ∈ surviving s n (t n) ↔ ω ∈ infiniteOrigin s := by
  filter_upwards [ae_confined hs ht] with ω hω
  by_cases h : InfiniteAt (lattice s ω) 0
  · filter_upwards [hω] with n hn
    exact iff_of_true ((coupled_long hn).mpr fun j _ => h j) h
  have q := h
  unfold InfiniteAt at q
  push Not at q
  obtain ⟨i,e⟩ := q
  filter_upwards [hω,hd.eventually (eventually_gt_atTop i)] with n hn hi
  exact iff_of_false (fun a => (coupled_long hn).mp a i hi e) h

theorem infinite_power_limit (hs : 0 < s) {t : ℕ → ℕ} (ht : subSide t)
    (hd : Tendsto t atTop atTop) (k r : ℕ) (d : Fin 3) :
    Tendsto (fun n => ∫ ω in surviving s n (t n), boxX s n k d ω ^ r ∂law 3 s) atTop
      (𝓝 (∫ ω in infiniteOrigin s, latX s k d ω ^ r ∂law 3 s)) := by
  obtain ⟨B,i,b⟩ := coordinate_domination hs k r d
  simp_rw [← integral_indicator (surviving_meas s _ _),← integral_indicator (infiniteOrigin_meas s)]
  refine tendsto_integral_of_dominated_convergence B (fun n =>
    ((boxX_int hs n k r d).indicator (surviving_meas s n (t n))).aestronglyMeasurable) i ?_ ?_
  · intro n
    filter_upwards [b] with ω h
    by_cases a : ω ∈ surviving s n (t n)
    · rw [Set.indicator_of_mem a]; exact h.2 n
    rw [Set.indicator_of_notMem a,norm_zero]
    exact (norm_nonneg _).trans (h.2 n)
  filter_upwards [detection hs ht hd,latX_agree hs k d] with ω ha he
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ha,he] with n hn hn'
  simp only [Set.indicator,hn,hn']

theorem sqrt_cut : subSide Nat.sqrt := by
  refine ⟨2,by decide,Eventually.of_forall fun n => ?_⟩
  rw [_root_.sq (side n)]
  exact Nat.mul_le_mul_right _ ((Nat.sqrt_le' n).trans (Nat.le_add_right ..))

theorem sqrt_diverges : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k^2)] with n hn using Nat.le_sqrt'.mpr hn

theorem finite_centered (hs : 0 < s) (n t k : ℕ) (d : Fin 3) :
    (∫ ω in surviving s n t, boxX s n k d ω ∂law 3 s) = 0 :=
  odd_integral hs n t (fun x => (x k d:ℝ)) (fun x => by simp)
    (show Integrable (boxX s n k d) (law 3 s) by simpa using boxX_int hs n k 1 d)

theorem infinite_centered (hs : 0 < s) (k : ℕ) (d : Fin 3) :
    (∫ ω in infiniteOrigin s, latX s k d ω ∂law 3 s) = 0 := by
  have a := infinite_power_limit hs sqrt_cut sqrt_diverges k 1 d
  simp only [pow_one,finite_centered hs] at a
  exact tendsto_nhds_unique a tendsto_const_nhds

theorem mean_zero (hs : 0 < s) (k : ℕ) : meanInfinite s k = 0 := by
  change (∫ ω in infiniteOrigin s, latX s k 0 ω ∂law 3 s) / theta 3 s = _
  rw [infinite_centered hs,zero_div]

def rawSecond (s : ℝ) (k : ℕ) :=
  ∫ ω in infiniteOrigin s, latticeDisplacement s k ω ^ 2 ∂law 3 s

theorem var_eq (hs : 0 < s) (k : ℕ) : varInfinite s k = rawSecond s k / theta 3 s := by
  simp [varInfinite,mean_zero hs,rawSecond]

theorem coefficient_reduction {K : ℝ} (hs : 0 < s) :
    Physical s K ↔ 0 < theta 3 s ∧ 0 < K ∧
      Tendsto (fun k => rawSecond s k / k) atTop (𝓝 K) := by
  constructor
  · rintro ⟨hθ,hK,_,κ,_,rfl,t⟩
    refine ⟨hθ,hK,(t.const_mul _).congr' (Eventually.of_forall fun k => ?_)⟩
    rw [var_eq hs,← mul_div_assoc,mul_div_cancel₀ _ hθ.ne']
  rintro ⟨hθ,hK,t⟩
  refine ⟨hθ,hK,physical_integrability hs,K/theta 3 s,div_pos hK hθ,
    (mul_div_cancel₀ _ hθ.ne').symm,(t.div_const _).congr' (Eventually.of_forall fun k => ?_)⟩
  dsimp only
  rw [var_eq hs]
  ring

end PD3
