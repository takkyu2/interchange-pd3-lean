module

public import PD3.BatchSmall

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s : ℝ} {n r m k M : ℕ} {R : ℕ → ℕ} {u : ℕ → ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {ω : Ω}

theorem total_small :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → SnapMix s R →
      BatchSmall (fun q n => markTotal s n (R n) (logRank q n)) := by
  obtain ⟨s₀,_,t⟩ := three_dimensions
  filter_upwards [choose_short,debit_wide,mass_limit,eventually_ge_atTop s₀,
    eventually_gt_atTop 0,tilt_negligible] with s c d v hs' hs t₀
  obtain ⟨η,p,y⟩ := exists_between (t s hs').2.2.1
  unfold MassLimit at v
  have cut : ∀ᶠ n in atTop, η ≤ Nm s n / V n := v.eventually (le_mem_nhds y)
  intro k R z mix
  refine BatchSmall.of_nn (fun _ _ => markTotal_nonneg ..) ?_
  intro u up un
  obtain ⟨Q,M,r,good,l⟩ := c _ up k R z
  filter_upwards [d k R z _ (up.mul (rate_slow r (slow_const 6) η))] with q j
  let C := 1 / envelope η
  have o : 0 < C := one_div_pos.mpr (by linarith only [envelope_ge p])
  have h : |-C| ≤ 1 / envelope η := by rw [abs_neg,abs_of_pos o]
  have w := mix _ (logRank_slow q) (fun n => byCard (lineWeight (-C))) (fun n S =>
    (slope_upper p h).2.1 S.card) _ up
  have cmp := (((l.add j).sub w).div_const C).add (t₀ _ up)
  simp only [add_zero,sub_zero,zero_div] at cmp
  refine ⟨_,cmp,?_⟩
  filter_upwards [good,cut,logRank_pos q] with n G e a
  have B := mul_le_mul_of_nonneg_left (slope_finite hs p e h G.1 G.2.1 G.2.2 a) (un n)
  rw [← sub_le_iff_le_add,le_div_iff₀ o]
  linarith only [B]

def coeff (s : ℝ) (n : ℕ) := 2 * ∫ ω, Phi s n ω ∂law 3 s

theorem square_small :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → SnapMix s R →
      BatchSmall (fun q n => markSquare s n (R n) (logRank q n) - coeff s n) := by
  filter_upwards [total_small,unseen_small,eventually_gt_atTop 0] with s a b hs
  intro k R z mix
  have y := BatchSmall.embed (fun q => mix _ (logRank_slow q)
    (fun _ _ _ => 1) (by intros; norm_num))
  refine (((y.sub (b k R z)).mul (slow_const 2)).sub (a k R z mix)).congr (fun q n => ?_)
  rw [markSquare_eq hs]
  unfold unseen coeff
  ring

theorem entry_coefficient :
    ∀ᶠ s : ℝ in atTop, ∃ R k, admissible k R ∧ Reorders s R ∧ SnapMix s R ∧
      BatchSmall (fun q n => markSquare s n (R n) (logRank q n) - coeff s n) ∧
      BatchSmall (fun q n => markTotal s n (R n) (logRank q n)) ∧
      BatchSmall (fun q n => unseen s n (R n) (logRank q n)) := by
  filter_upwards [snap_reorders,square_small,total_small,unseen_small] with s h a b d
  obtain ⟨R,k,z,r,m⟩ := h
  exact ⟨R,k,z,r,m,a k R z m,b k R z m,d k R z⟩

end Marks

end PD3
