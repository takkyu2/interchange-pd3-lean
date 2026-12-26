module

public import PD3.FewLabels
public import PD3.ResidualTest

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks Gap Gap.Wind Pulse VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {s u η : ℝ} {n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}

theorem few_small :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → ∀ g, Polylog g →
      BatchSmall (fun q n => ∫ ω, few (Fin (logRank q n)) s n (R n) (g n) ω ∂law 3 s) := by
  obtain ⟨s₀,_,w⟩ := three_dimensions
  filter_upwards [budget_wide,mass_limit,eventually_ge_atTop s₀] with s d v h
  have a := (w s h).2.2.1
  let η : ℝ := min 1 (theta 3 s / 4)
  have p : 0 < η := lt_min zero_lt_one (by positivity)
  have l : η ≤ 1 := min_le_left ..
  have t : 2 * η < theta 3 s := by unfold η; linarith [min_le_right (1:ℝ) (theta 3 s / 4)]
  unfold MassLimit at v
  intro k R y g b
  refine ((d k R y).mul (slow_const (1/η))).mono ?_
  filter_upwards [logRank_large ((slow_const (1/η)).mul (b.add (slow_const 1)))] with q e
  filter_upwards [v.eventually (le_mem_nhds t),e,logRank_pos q] with n j m z
  let _ : NeZero (logRank q n) := ⟨z.ne'⟩
  have u : g n + 1 ≤ η * Fintype.card (Fin (logRank q n)) := by
    rw [Fintype.card_fin,mul_comm,← div_le_iff₀ p,div_eq_inv_mul,← one_div]
    exact m
  rw [abs_of_nonneg (integral_nonneg (few_nn _ _ _ _ _)),← integral_const_mul]
  exact integral_mono (few_int ..) ((budget_formula ..).1.const_mul _) (few_le p l j u _)


theorem rate_slow (ζ : Fin k → R3) {m : ℕ → ℝ} (h : Polylog m) :
    Polylog (fun n => rate ζ (m n)) := by
  have c := slow_const (vol (Fin k))
  have r := slow_const (radius ζ)
  exact (c.mul (h.mul r)).add (c.mul (c.mul ((slow_const 4).mul
    (h.mul ((slow_const 2).mul r)))))

theorem gap_small (v : VectorReorders s R) (ζ : Fin k → R3)
    (x : (Fin k → ℝ) → ℝ) :
    BatchSmall (fun q n => ∫ ω, vectorGap s n (R n)
      (residual (I := Fin (logRank q n)) ζ x) ω ∂law 3 s) := by
  refine BatchSmall.embed fun q => LogNegligible.power ?_
  obtain ⟨z,w,t⟩ := v _ _ _ (logRank_slow q) (slow_const 2) (rate_slow ζ (logRank_slow q))
  refine w.mono ?_
  filter_upwards [t] with n a
  have h : 0 ≤ rate ζ (logRank q n) := by
    have := radius_pos ζ
    unfold rate vol
    positivity
  refine a (by norm_num) h _ (Fintype.card_fin _) _ (residual_small ζ x) ?_
  simpa only [vol,Fintype.card_fin] using
    residual_smooth (I := Fin (logRank q n)) ζ x


theorem xRead_bound {f : Test I} (p : VectorOrder.Small f u) (s : ℝ) (n r : ℕ) (ω : Ω) :
    |xRead s n r f ω| ≤ u :=
  (abs_mean _ fun _ => p ..).trans_eq (Law.const ..)

theorem xRead_int {f : Test I} (p : VectorOrder.Small f u) (s : ℝ) (n r : ℕ) :
    Integrable (xRead s n r f) (law 3 s) :=
  (integrable_const u).mono' (xRead_meas s n r f).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact xRead_bound p s n r ω)

def redraw (s : ℝ) (n r : ℕ) (f : Test I) (ω : Ω) :=
  xRead s n r f ω + vectorGap s n r f ω

theorem redraw_eq (s : ℝ) (n r : ℕ) (f : Test I) (ω : Ω) :
    redraw s n r f ω = (batch I (Point 3 n)).E (fun x =>
      (shuffle (liveSet s n ω r x)).E (fun ρ =>
        f (liveSet s n ω r x) ρ (xLength s n ω x) (xVector s n ω x))) := by
  rw [redraw,vectorGap,vectorDelta,Law.sub]
  unfold xRead VectorOrder.offer xLength xVector liveSet
  ring

theorem redraw_price (s : ℝ) (n r : ℕ) (ζ : Fin k → R3) (x : (Fin k → ℝ) → ℝ)
    (h : 1 ≤ u) (ω : Ω) :
    |redraw s n r (residual (I := I) ζ x) ω| ≤
      Stein.fee (Fin k) 1 * (1/u) * (1+radius ζ ^ 2 * xRead s n r (vecEnergy I) ω) +
      (2 * u^2 * radius ζ^2) * (xRead s n r (vecPeak I) ω + xRead s n r (vecTotal I) ω) +
      2 * few I s n r u ω := by
  rw [redraw_eq]
  have a := abs_mean (batch I (Point 3 n)) fun l =>
    rank_error x h (xLength s n ω l) ζ (xVector s n ω l) (liveSet s n ω r l)
  simp only [risk,Law.add,Law.const_mul,Law.const] at a
  exact a


end Blocks

end PD3
