module

public import PD3.RoamRadius

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap.Wind
open Slots Canopy Probe.Layout

set_option synthInstance.maxSize 512
variable {s δ u low : ℝ} {n B J k i t d M : ℕ}

/- The excursion bound is needed only for excursions at the scale of the
side length. The conclusion is uniform in every positive time budget. -/
set_option maxHeartbeats 700000 in
theorem roam_scale :
    ∀ᶠ s : ℝ in atTop, ∀ Q : ℕ → ℝ, Polylog Q →
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ (x : Point 3 n) (U : Finset (Point 3 n)) (M : ℕ), 0 < M →
      ball (ground 3 n (by decide)) x (side n / 16) ⊆ U →
      sideR n ^ 2 * (spatialLaw s n).prob (fun σ => roam x U M σ) ≤ M * Q n →
      V n * (spatialLaw s n).prob (fun σ => roam x U M σ ∧
        (orbitIn univ σ x).card ≤ M) ≤ M * logSide n ^ k := by
  let B := max (max 100000 (81^4*320^2)) (8^111)
  have b : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have a : Ample B := (le_max_right ..).trans (le_max_left ..)
  filter_upwards [Gap.adapt b a (le_max_right ..),eventually_ge_atTop 1] with s o z
  obtain ⟨P,u,δ,hs,dt,cost⟩ := o
  have h : 0 < s := zero_lt_one.trans_le z
  have sz : 16 ≤ B^P.n := by
    have e : (16:ℝ) ≤ (↑(B^P.n:ℕ):ℝ) := by linarith only [z,cost.2.2.2.1]
    exact_mod_cast e
  intro Q y
  let R := B^P.n
  let r n := width B R (testLevel n)
  let A n := anchorLoss B (offset P.n (testLevel n)) R (r n) (fineLevel n)
    (32*s/thinning n) (thinning n)
  have rr := (slow_const 64).mul (width_small B R)
  have e := anchor_small (offset_small B P.n) (width_small B R) fine_small
    (active_small s) inv_thin R
  have c := ((((slow_const 4096).mul e).mul ((slow_const 1).add y.abs)).add
    ((slow_const 4).mul (tax_small B P.n h cost.2.1 u).abs))
  obtain ⟨k,w⟩ := (rr.add ((slow_const 2).mul (cap_small P.a))).add c.abs
  refine ⟨k,?_⟩
  filter_upwards [level_ok b P.a,offset_fits b P.a P.n,rr.lt_side,w] with n g j r₀ e₀
  intro x U M m f q
  let C := capacity P.a (testLevel n)
  have cp : 0 < C := P.a.N_pos.trans_le (mult_bounds P.a _).2.2.1
  let D := 4096 * A n * (1+|Q n|) + 4*|V n * tax B P.n s δ u n|
  have v : 64 * (r n:ℝ) + 2*C + |D| ≤ logSide n ^ k := (le_abs_self _).trans e₀.2
  have cut := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) M)
  by_cases small : (M:ℝ)*(64*(r n:ℝ)+2*C) ≤ V n
  case neg =>
    refine (mul_le_of_le_one_right (V_pos n).le (Law.prob_mem ..).2).trans ?_
    exact (not_le.mp small).le.trans ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (abs_nonneg _)) (Nat.cast_nonneg _)).trans cut)
  have rp : 0 < r n := lt_of_lt_of_le (by decide)
    (sz.trans (width_room b P.n (testLevel n)).1)
  have sp : (M:ℝ)*C ≤ V n / 2 := by
    linarith only [small,mul_nonneg (Nat.cast_nonneg (α := ℝ) M)
      (Nat.cast_nonneg (α := ℝ) (r n))]
  obtain ⟨d,rd,dy,line,prob⟩ := roam_radius rp ((le_abs_self _).trans r₀.le) m
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _)).trans small)
  have dn : 64*d ≤ side n := by unfold sideR at dy; exact_mod_cast dy
  have h₁ : 0 < side n := by unfold side; omega
  have f₀ : ball (ground 3 n (by decide)) x (2*d) ⊆ U := by
    intro v l
    exact f (mem_ball.mpr ((mem_ball.mp l).trans (by omega)))
  have r₁ := physical_roam g.1 P g.2 dt cost hs (top_fine n) j sz (thinning_pos n)
    (thinning_half n) f₀ rd (by omega) line sp
  have h₂ := thinning_pos n
  have hk : 0 ≤ A n := anchor_nonneg _ _ _ _ _ h₂ (by positivity)
  have p₀ := (spatialLaw s n).prob_mem (fun σ => roam x U M σ)
  have F := prob _ _ p₀.1 p₀.2 (abs_nonneg _) (q.trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)))
  refine (scale_roam (e := tax B P.n s δ u n) m (rp.trans_le rd) hk ?_ F).trans ?_
  · simpa only [tax,add_assoc] using r₁
  exact (mul_le_mul_of_nonneg_left ((le_abs_self D).trans
    (le_add_of_nonneg_left (by positivity))) (Nat.cast_nonneg _)).trans cut

end Gap.Wind

end PD3
