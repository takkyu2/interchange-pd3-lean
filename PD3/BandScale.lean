module

public import PD3.BandSplit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
open Toth34.Grid Canopy MarkedCurrent Pin
variable {s : ℝ}

/-- The unobserved gap after a given prefix can be reduced below any
prescribed fixed positive power of the side. -/
theorem return_scales :
    ∀ᶠ s : ℝ in atTop, ∀ k r : ℕ, 0 < k → ∃ (a : ℕ → ℕ) (c e : ℕ → ℝ),
      PowerDecay c ∧ Rapid e ∧
      ∀ᶠ n in atTop, (2 * a n + 1)^r ≤ side n ∧ 0 ≤ c n ∧ 0 ≤ e n ∧
        ∀ M : ℕ, M^k * side n ≤ volumeN n ^ k → ReturnTest s n (a n) M (c n) (e n) := by
  let B := max (max 100000 (81^4*320^2)) (8^111)
  have b : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have a : Ample B := (le_max_right ..).trans (le_max_left ..)
  have z : 8^111 ≤ B := le_max_right ..
  filter_upwards [Gap.adapt b a z] with s h
  obtain ⟨P,t,d,hs,dt,cost⟩ := h
  intro k r p
  let W := 20*k+10*r
  have w : 20 ≤ W := by unfold W; omega
  have w₀ : 0 < W := by omega
  refine ⟨localCut B W,_,_,rate_decay b w₀ P.a P.n s d,
    fail_rapid b w₀ P.a (B^P.n) (t^103),?_⟩
  filter_upwards [level_ok b P.a,eventually_ge_atTop (B^P.n),
    fit_reach b (by omega : 10 ≤ W) P.a P.n,gap_fits b p (by unfold W; omega : 20*k ≤ W) P.a P.n,
    (span_top (B := B) (by omega) w₀).eventually (eventually_ge_atTop 3)]
      with n g rad e f hn
  have tp : 0 < t := by linarith [cost.1]
  have u : 2*localCut B W n + 1 ≤ (span B W n)^10 := by
    have z : 1 ≤ localCut B W n := Nat.one_le_pow 9 _ (by omega)
    have a := Nat.mul_le_mul_right (localCut B W n) hn
    rw [pow_succ']
    unfold localCut at *
    omega
  have y := Nat.pow_le_pow_left u r
  rw [← pow_mul] at y
  refine ⟨y.trans (fit_span g.1 (by unfold W; omega)),sqrt_nonneg _,by unfold depthCost; positivity,?_⟩
  intro M h x m H hH hu
  have i := f M h
  exact physical_initial g.1 P g.2 dt cost hs (rad.trans (Nat.le_add_right n 3))
    (Nat.div_le_self _ W) e.1 e.2.1 i.1 i.2 hH hu

theorem scale_pay :
    ∀ᶠ s : ℝ in atTop, ∀ k r : ℕ, 0 < k →
    ∃ z : ℕ → ℝ, PowerDecay z ∧ ∀ᶠ n in atTop,
      ∀ b M t : ℕ, side n < b^r → b ≤ M → M^k * side n ≤ volumeN n^k →
      2 ≤ t → t ≤ b →
      before s n (b-1) t - before s n M t ≤ 2*(t:ℝ) * z n := by
  filter_upwards [return_scales,simple_moment,eventually_gt_atTop 0] with s h u hs
  obtain ⟨l,v⟩ := u
  intro k r p
  obtain ⟨a,c,e,d,g,f⟩ := h k r p
  refine ⟨_,term_decay hs d g l,?_⟩
  filter_upwards [v,f] with n i j
  intro b M t b₀ b₁ b₂ y w
  have z := pay_test hs j.2.1 j.2.2.1 (j.2.2.2 M b₂) i
  have l : 2*a n+1 < b := lt_of_not_ge fun q =>
    not_le.mpr b₀ ((Nat.pow_le_pow_left q r).trans j.1)
  have m : M ≤ volumeN n := by
    apply le_of_pow_le_pow_left₀ p.ne' (Nat.zero_le _)
    exact (Nat.le_mul_of_pos_right _ (by unfold side; omega : 0 < side n)).trans b₂
  exact band_clip hs z l b₁ y w (b₁.trans m)



end Gap.Wind

end PD3
