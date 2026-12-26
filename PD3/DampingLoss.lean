module

public import PD3.TopGaussian

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Detect
open Real Stein Marks Blocks VectorOrder Gap Gap.Wind
variable {θ K c s : ℝ} {v w : R3} {k n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {S : Finset I} {ρ : Equiv.Perm I} {b : I → R3}


def diffTest (θ c : ℝ) (v : R3) : Test I :=
  fun S ρ x b => |defectPhase θ c v S ρ x b|

theorem diff_small (θ c : ℝ) (v : R3) :
    VectorOrder.Small (diffTest (I := I) θ c v) 1 := by
  intro S ρ x b
  rw [diffTest,abs_abs]; exact defect_small θ c v S ρ x b

theorem diff_price (s θ c : ℝ) (v : R3) (n r : ℕ) :
    (avg s n r (diffTest (I := I) θ c v))^2 ≤
      4 * avg s n r (phaseLoss (I := I) θ c v) := by
  let w : Test I := fun S ρ x b => 4 * phaseLoss θ c v S ρ x b
  have e : xRead s n r w = fun ω => 4 * xRead s n r (phaseLoss (I := I) θ c v) ω := by
    funext ω; unfold xRead w; rw [Law.const_mul]
  have t : Integrable (xRead s n r w) (law 3 s) := by
    rw [e]
    exact (xRead_int (phaseLoss_small θ c v) s n r).const_mul _
  have z := avg_sq (diff_small θ c v) (fun S ρ x b => by
    unfold w phaseLoss diffTest; rw [sq_abs]; exact le_of_eq (by ring)) t
  unfold avg at *
  rwa [e,integral_const_mul] at z

theorem diff_limit (p : 0 < theta 3 s) (h : Ranked s) (u : admissible m R)
    (B : BatchSmall (fun q => budgetAvg s R (logRank q))) (g : EmpiricalLaw s R)
    (e : Match s K v) :
    ∀ᶠ q : ℕ in atTop, Tendsto (fun n =>
      avg s n (R n) (diffTest (I := Fin (logRank q n)) (theta 3 s) (strength K v) v))
      atTop (𝓝 0) := by
  filter_upwards [phaseLoss_limit p h u B g e] with q d
  have l := (d.const_mul 4).sqrt
  rw [mul_zero,sqrt_zero] at l
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ l
  intro n
  rw [norm_eq_abs]
  exact le_sqrt_of_sq_le (by rw [sq_abs]; exact diff_price ..)

def detectCost (c : ℝ) := 2 / exp (-(c+1))

def sensitivity (θ c : ℝ) := (3 + detectCost c * (4*c)) / θ

theorem detect_pos (c : ℝ) : 0 < detectCost c := by unfold detectCost; positivity

theorem sensitivity_pos (t : 0 < θ) (h : 0 ≤ c) : 0 < sensitivity θ c := by
  have := detect_pos c
  unfold sensitivity
  positivity


theorem detect_control {A B H u z : ℝ} (h : 0 ≤ c) (hz : 0 ≤ z)
    (hb : B ∈ Set.Icc (0:ℝ) 1)
    (d : |A-B| ≤ 3/θ*u) (e : |A-H| ≤ 1/θ*u) :
    A * min 1 |z-c| ≤ sensitivity θ c * u +
      detectCost c * |damp (B*z) - damp (H*c)| := by
  have r : B * min 1 |z-c| ≤ detectCost c * |damp (B*z) - damp (B*c)| := by
    simp only [damp,max_eq_left (mul_nonneg hb.1 hz),max_eq_left (mul_nonneg hb.1 h)]
    exact stir hb.1 hb.2 h z
  have a := (le_abs_self ((A-B)*min 1 |z-c|)).trans (by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ min (1:ℝ) |z-c| from le_min zero_le_one (abs_nonneg _))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (min_le_left ..)).trans d :
      |(A-B)*(min 1 |z-c|)| ≤ 3/θ*u)
  have f : |H-B| ≤ 1/θ*u + 3/θ*u :=
    (abs_sub_le H A B).trans (add_le_add (by rwa [abs_sub_comm]) d)
  have g := damp_lip (H*c) (B*c)
  rw [← sub_mul,abs_mul,abs_of_nonneg h] at g
  have t := (abs_sub_le (damp (B*z)) (damp (H*c)) (damp (B*c))).trans
    (add_le_add le_rfl (g.trans (mul_le_mul_of_nonneg_right f h)))
  have b := r.trans (mul_le_mul_of_nonneg_left t (detect_pos c).le)
  unfold sensitivity
  simp only [div_eq_mul_inv] at a b ⊢
  linarith only [a,b]

theorem profile_one {x : ℝ} (p : 0 < θ) (e : 0 ≤ x) :
    profile θ (fun _ : Fin 1 => x) 0 = proportion θ x := by
  rw [profile,scale,Fin.sum_univ_one,proportion,max_eq_left (div_nonneg e p.le)]
  rcases le_total x θ with g|g
  · rw [max_eq_left g,min_eq_right ((div_le_one p).mpr g)]
  rw [max_eq_right g,div_self (p.trans_le g).ne',min_eq_left ((one_le_div p).mpr g)]

theorem props_unit [Nonempty I] (S : Finset I) (ρ : Equiv.Perm I) :
    props S ρ 1 0 ∈ Set.Icc (0:ℝ) 1 := by
  rw [props_eq]
  exact ⟨(profile_norm _ (fraction_nn S ρ 1)).1 _,
    (le_abs_self _).trans (profile_unit _ (fraction_nn S ρ 1) _)⟩

theorem stage_unit [Nonempty I] (S : Finset I) (ρ : Equiv.Perm I) :
    stage S ρ ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨u,w⟩ := props_unit S ρ
  exact ⟨mul_nonneg u (sub_nonneg.mpr w),
    (mul_le_of_le_one_right u (sub_le_self _ u)).trans w⟩


end Detect

end PD3
