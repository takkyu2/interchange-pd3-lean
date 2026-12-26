module

public import PD3.Growing
public import PD3.Short
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open scoped ENNReal

theorem power_ratio {t : ℕ → ℕ} {d n : ℕ}
    (h : t n ^ d * side n ≤ side n ^ d) : ((t n:ℝ) / side n)^d ≤ 1 / side n := by
  have l := side_pos n
  rw [le_div_iff₀ l,div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos l _),one_mul]
  exact_mod_cast h

theorem subSide.smallSide {t : ℕ → ℕ} (h : subSide t) : smallSide t := by
  obtain ⟨d,hd,ht⟩ := h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht,inv_side_limit.eventually (gt_mem_nhds (pow_pos hε d))] with n hn en
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact lt_of_pow_lt_pow_left₀ d hε.le ((power_ratio hn).trans_lt en)

theorem fixed_subSide (k : ℕ) : subSide (fun _ => k) := by
  refine ⟨2,by decide,?_⟩
  filter_upwards [eventually_ge_atTop (k^2)] with n hn
  rw [_root_.sq (side n)]
  exact Nat.mul_le_mul_right _ (hn.trans (Nat.le_add_right ..))

theorem escape_summable {s : ℝ} (hs : 0 < s) {t : ℕ → ℕ} (ht : subSide t) :
    Summable fun n => (law 3 s).real (escaped s n (t n)) := by
  obtain ⟨d,hd,h⟩ := ht
  let r := d*2
  let C : ℝ := 4^r * r.factorial * jumpExp s
  have b : Summable (fun n : ℕ => 1 / (side n:ℝ)^2) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
      (show Injective side from fun _ _ e => Nat.add_right_cancel e)
  refine (b.mul_right C).of_norm_bounded_eventually_nat ?_
  filter_upwards [h] with n hn
  rw [Real.norm_of_nonneg measureReal_nonneg]
  refine (escape_bound hs n (t n) r (by unfold r; positivity)).trans ?_
  have cp : 0 ≤ C := by unfold C jumpExp; positivity
  apply mul_le_mul_of_nonneg_right _ cp
  rw [show r = d*2 from rfl,pow_mul,← one_pow 2,← div_pow]
  exact pow_le_pow_left₀ (by positivity) (power_ratio hn) _

theorem ae_confined {s : ℝ} (hs : 0 < s) {t : ℕ → ℕ} (ht : subSide t) :
    ∀ᵐ ω ∂law 3 s, ∀ᶠ n : ℕ in atTop, 2 * travel s n (t n) ω ≤ n := by
  have a := (escape_summable hs ht).tsum_ofReal_ne_top
  simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at a
  exact (ae_eventually_notMem a).mono fun ω h => h.mono fun n hn => le_of_not_gt hn

/-- A single realization couples all the prefix positions, including actual lifts. -/
theorem growing_path {s : ℝ} (hs : 0 < s) {t : ℕ → ℕ} (ht : subSide t) :
    ∀ᵐ ω ∂law 3 s, ∀ᶠ n : ℕ in atTop, ∀ k ≤ t n,
      (box s n ω)^[k] 0 = (lattice s ω)^[k] 0 ∧ S s n ω 0 k = (lattice s ω)^[k] 0 := by
  filter_upwards [ae_confined hs ht] with ω hω
  filter_upwards [hω] with n hn k hk
  exact confined ((Nat.mul_le_mul_left 2 (travel_mono s n ω hk)).trans hn)

theorem lattice_path {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ∀ᵐ ω ∂law 3 s, ∀ᶠ n : ℕ in atTop, S s n ω 0 k = (lattice s ω)^[k] 0 :=
  (ae_confined hs (fixed_subSide k)).mono fun _ a => a.mono fun _ h => (confined h).2

end PD3
