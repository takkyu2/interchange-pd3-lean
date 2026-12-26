module

public import PD3.OneAxis
public import PD3.WindingLimit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Marks VectorOrder Blocks
open scoped BoundedContinuousFunction
variable {s K : ℝ} {R : ℕ → ℕ}

theorem Blocks.AxisEnd.cuts (h : AxisEnd s K 0) : CutLimit s K := by
  intro k g hg
  let F (z : Fin k → ℝ × ℝ) := min (∑ i, (z i).2 ^ 2) (k:ℝ)
  have a : Continuous F := by unfold F; fun_prop
  have b (z) : F z ∈ Set.Icc (0:ℝ) k :=
    ⟨le_min (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _),min_le_right ..⟩
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (hg.norm.continuousOn
    (s := Set.Icc (0:ℝ) k))
  let G : C((Fin k → ℝ × ℝ), ℝ) := ⟨fun z => g (F z),hg.comp a⟩
  have u (z) : ‖G z‖ ≤ M := hM (Set.mem_image_of_mem _ (b z))
  let φ := BoundedContinuousFunction.mkOfBound G (M+M) fun x y =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (u x) (u y))
  have v := h k φ
  simp only [cutEnergy,cutInf,clipSum,Finset.sum_range]
  exact v

theorem FiniteWindow.of_coeff (f : FiniteWindow s) (c : Tendsto (coeff s) atTop (𝓝 K)) :
    WindowLimit s K := by
  intro a b x y z
  have h := (f a b x y z).add (c.mul_const (windowFactor a b))
  simpa only [coeff,sub_add_cancel,zero_add] using h

theorem WindingLimit.coeff_limit (h : WindingLimit s K) : Tendsto (coeff s) atTop (𝓝 K) := by
  unfold coeff
  simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using h.2.2.2.1.const_mul 2

/-- For each fixed K ≥ 0 the mean-square concentration of the pin sum is
equivalent to `WindingLimit s K`, including the rank tail and square uniform integrability. -/
theorem scalar_criterion :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, 0 ≤ K →
      (WindingLimit s K ↔ BernConcentration s K) ∧
      (BernConcentration s K → (∀ d, AxisEnd s K d) ∧ WindowLimit s K) := by
  obtain ⟨s₀,_,init⟩ := ranked_and_mass
  filter_upwards [mixture_law,bern_iff_moments,finite_window_all,eventually_ge_atTop s₀,
    eventually_gt_atTop 0] with s h u w t hs
  obtain ⟨_,b,v,_,m,_⟩ := init s t
  obtain ⟨R,_,_,_,_,_,_,l,_,e⟩ := h
  intro K p
  have a (y : BernConcentration s K) := axis_end hs ((e K).mpr y) b m v l p
  exact ⟨⟨fun g => (u K).mpr ⟨g.coeff_limit,g.upper hs⟩,
    fun y => (a y 0).cuts.winding hs p ((u K).mp y).2⟩,
    fun y => ⟨a y,w.of_coeff ((u K).mp y).1⟩⟩


theorem windowFactor_pos {a b : ℝ} (p : a < b) (q : b < 1) : 0 < windowFactor a b := by
  have z := mul_pos (sub_pos.mpr p) (show 0 < 2-a-b by linarith)
  unfold windowFactor
  linarith

theorem FiniteWindow.coeff_iff (f : FiniteWindow s) {a b : ℝ} (x : 0 < a) (y : a < b)
    (z : b < 1) :
    Tendsto (coeff s) atTop (𝓝 K) ↔
      Tendsto (fun n => ∫ ω, window s a b n ω ∂law 3 s) atTop (𝓝 (K*windowFactor a b)) := by
  refine ⟨fun c => f.of_coeff c _ _ x y z,?_⟩
  intro g
  have v := (g.sub (f a b x y z)).div_const (windowFactor a b)
  unfold coeff
  simpa only [sub_sub_cancel,sub_zero,mul_div_cancel_right₀ _ (windowFactor_pos y z).ne']
    using v

theorem window_iff :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, WindowLimit s K ↔ Tendsto (coeff s) atTop (𝓝 K) := by
  filter_upwards [finite_window_all] with s f
  intro K
  refine ⟨fun g => ?_,f.of_coeff⟩
  exact (f.coeff_iff (a := 1/4) (b := 3/4) (by norm_num) (by norm_num) (by norm_num)).mpr
    (g _ _ (by norm_num) (by norm_num) (by norm_num))


theorem scalar_winding_iff :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, 0 ≤ K →
      (WindingLimit s K ↔ Tendsto (coeff s) atTop (𝓝 K) ∧ MomentUpper s (13*K^2/24) 2) ∧
      (WindingLimit s K ↔ WindowLimit s K ∧ MomentUpper s (13*K^2/24) 2) ∧
      (WindingLimit s K → (∀ d, AxisEnd s K d) ∧ WindowLimit s K) := by
  filter_upwards [scalar_criterion,bern_iff_moments,window_iff] with s a b c
  intro K h
  obtain ⟨u,v⟩ := a K h
  exact ⟨u.trans (b K),by rw [c K]; exact u.trans (b K),v ∘ u.mp⟩


end PD3
