module

public import PD3.Macro
public import PD3.Orbits

/-! The unrounded moving normalization and the precise missing mass. -/

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

def square (n : ℕ) : ℕ := (side n)^2

def longCount (s : ℝ) (n t : ℕ) (ω : Ω) : ℕ :=
  ∑ C ∈ (loops s n ω).filter (fun C => t < C.card), C.card

def Nm (s : ℝ) (n : ℕ) : ℝ :=
  (square n:ℝ) + ∫ ω, (longCount s n (square n) ω:ℝ) ∂law 3 s

theorem longCount_eq (s : ℝ) (n t : ℕ) (ω : Ω) :
    (longCount s n t ω:ℝ) = longFraction n (box s n ω) t * V n := by
  rw [longCount,loops,cut_sum (box_inj ..) (box_mem s n ω),longFraction,size_eq]
  exact (div_mul_cancel₀ _ (V_pos n).ne').symm

theorem longCount_integrable (s : ℝ) (n t : ℕ) :
    Integrable (fun ω => (longCount s n t ω:ℝ)) (law 3 s) := by
  simp_rw [longCount_eq]
  exact (mass_expectation s n t).1.mul_const _

theorem Nm_pos (s : ℝ) (n : ℕ) : 0 < Nm s n :=
  add_pos_of_pos_of_nonneg (by unfold square side; positivity)
    (integral_nonneg fun _ => Nat.cast_nonneg _)

theorem Nm_eq (s : ℝ) (n : ℕ) :
    Nm s n / V n = 1 / (side n:ℝ) + torusTail 3 s (square n) n := by
  unfold Nm
  simp_rw [longCount_eq]
  rw [integral_mul_const,(mass_expectation s n (square n)).2,add_div,
    mul_div_cancel_right₀ _ (V_pos n).ne']
  have h : 0 < (side n:ℝ) := by unfold side; positivity
  rw [square,V,volumeN,Nat.cast_pow,Nat.cast_pow]
  field_simp

theorem inv_side_limit : Tendsto (fun n => 1 / (side n:ℝ)) atTop (𝓝 0) := by
  apply Tendsto.const_div_atTop
  exact tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n => show n ≤ side n by unfold side; omega) tendsto_id)

theorem square_limit : Tendsto square atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ square n by
    unfold square side
    exact (Nat.le_add_right ..).trans (Nat.le_pow (by decide))) tendsto_id

theorem square_sublinear : Tendsto (fun n => (square n:ℝ) / V n) atTop (𝓝 0) := by
  refine inv_side_limit.congr (fun n => ?_)
  have h : 0 < (side n:ℝ) := by unfold side; positivity
  rw [square,V,volumeN,Nat.cast_pow,Nat.cast_pow]
  field_simp

theorem fraction_integrable (s : ℝ) (n t : ℕ) :
    Integrable (fraction s n t) (law 3 s) := by
  have h := (mass_expectation (dim := 3) s n t).1
  simp_rw [long_compl] at h
  have z := (integrable_const (μ := law 3 s) (1:ℝ)).sub h
  exact z.congr (ae_of_all _ fun ω => by simp [Pi.sub_apply])

theorem mean_fraction (s : ℝ) (n t : ℕ) :
    ∫ ω, fraction s n t ω ∂law 3 s = 1 - torusTail 3 s t n := by
  have h := (mass_expectation (dim := 3) s n t).2
  simp_rw [long_compl] at h
  rw [integral_sub (integrable_const _) (fraction_integrable ..),integral_const] at h
  simp at h
  linarith only [h]

theorem short_prob_bound (s : ℝ) (n t : ℕ) {δ : ℝ} (hd : 0 < δ) :
    1 - torusTail 3 s t n ≤ 2*δ + badProb s δ n t := by
  let A := {ω | 2*δ < fraction s n t ω}
  have m : MeasurableSet A :=
    measurable_event s n (fun π => 2*δ < shortMass (sites 3 n) π t)
  have h : Integrable (A.indicator (1 : Ω → ℝ)) (law 3 s) := (integrable_const _).indicator m
  have e (ω) : fraction s n t ω ≤ 2*δ + A.indicator (1 : Ω → ℝ) ω := by
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h, Pi.one_apply]
      exact (short_mem ..).2.trans (le_add_of_nonneg_left (by positivity))
    rw [Set.indicator_of_notMem h, add_zero]
    exact not_lt.mp h
  have b := integral_mono (fraction_integrable s n t) ((integrable_const _).add h) e
  simp only [Pi.add_apply] at b
  rw [mean_fraction,integral_add (integrable_const _) h,integral_indicator_one m,
    integral_const] at b
  simpa [A,badProb] using b

theorem tail_anti (s : ℝ) (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    torusTail 3 s b n ≤ torusTail 3 s a n :=
  measureReal_mono (fun _ he i hi => he i (hi.trans_le h))

theorem Nm_bounds {s₀ δ : ℝ} {m₀ : ℕ} (a : MassTail s₀ δ m₀) (hd : 0 < δ)
    {s : ℝ} (hs : s₀ ≤ s) (hp : 0 < s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, 1 - 2*δ - ε < Nm s n / V n ∧ Nm s n / V n < theta 3 s + ε := by
  obtain ⟨k,hk⟩ := ((cutoff_limit (dim := 3) s).eventually
    (gt_mem_nhds (show theta 3 s < theta 3 s + ε by linarith))).exists
  have u := inv_side_limit.add (volume_limit (dim := 3) (by decide) s hp k)
  rw [zero_add] at u
  filter_upwards [(a.sublinear hd hs square_sublinear).eventually (gt_mem_nhds he),
    square_limit.eventually (eventually_ge_atTop k),
    u.eventually (gt_mem_nhds hk)] with n hn hnk en
  rw [Nm_eq]
  refine ⟨?_,lt_of_le_of_lt (add_le_add le_rfl (tail_anti s n hnk)) en⟩
  have l : 0 ≤ 1 / (side n:ℝ) := by positivity
  linarith only [l, short_prob_bound s n (square n) hd,
    show badProb s δ n (square n) < ε from hn]

/-- The precise missing estimate is on the mass in (k,L²], first taking
the volume large for fixed k and then taking k large. -/
def NoMiddle (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    torusTail 3 s k n - torusTail 3 s (square n) n < ε

theorem Nm_limit_iff {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => Nm s n / V n) atTop (𝓝 (theta 3 s)) ↔ NoMiddle s := by
  have lim := cutoff_limit (dim := 3) s
  have lim' := volume_limit (dim := 3) (by decide) s hs
  constructor
  · intro l ε he
    filter_upwards [lim.eventually (gt_mem_nhds (show theta 3 s < theta 3 s + ε by linarith))]
      with k hk
    have a := ((lim' k).sub l).add inv_side_limit
    filter_upwards [a.eventually (gt_mem_nhds (show latticeTail 3 s k - theta 3 s + 0 < ε by
      linarith only [show latticeTail 3 s k < theta 3 s + ε from hk]))] with n hn
    change torusTail 3 s k n - Nm s n / V n + 1 / (side n:ℝ) < ε at hn
    rw [Nm_eq] at hn
    linarith only [hn]
  intro gap
  apply tendsto_order.2
  constructor
  · intro b hb
    let ε := (theta 3 s - b)/2
    have hε : 0 < ε := by unfold ε; linarith
    obtain ⟨k,hk,ek⟩ := ((gap ε hε).and (lim.eventually (lt_mem_nhds
      (show b+ε < theta 3 s by unfold ε; linarith)))).exists
    filter_upwards [hk,(lim' k).eventually (lt_mem_nhds ek)] with n hn en
    rw [Nm_eq]
    linarith only [hn,show b+ε < torusTail 3 s k n from en,
      show 0 ≤ 1 / (side n:ℝ) by positivity]
  intro b hb
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds hb)).exists
  have h := inv_side_limit.add (lim' k)
  rw [zero_add] at h
  filter_upwards [h.eventually (gt_mem_nhds hk), square_limit.eventually
    (eventually_ge_atTop k)] with n en hn
  rw [Nm_eq]
  exact (add_le_add le_rfl (tail_anti s n hn)).trans_lt en

end PD3
