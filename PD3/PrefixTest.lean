module

public import PD3.TargetWindow
public import PD3.RankedLimit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open scoped BoundedContinuousFunction

def clipSum (k : ℕ) (a : ℕ → ℝ) : ℝ := min (∑ i ∈ range k, a i) k

theorem clipSum_tendsto {a : ℕ → ℝ} (h : Summable a) :
    Tendsto (fun k => clipSum k a) atTop (𝓝 (∑' i, a i)) := by
  have q := h.hasSum.tendsto_sum_nat
  refine q.congr' ?_
  have b : ∑' i, a i < (∑' i, a i)+1 := by linarith
  filter_upwards [q.eventually (gt_mem_nhds b),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((∑' i, a i)+1))] with n hn en
  exact (min_eq_left (hn.le.trans en)).symm

theorem clipSum_bounds {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (k : ℕ) :
    clipSum k a ∈ Set.Icc (0:ℝ) k :=
  ⟨le_min (sum_nonneg fun i _ => ha i) (Nat.cast_nonneg _), min_le_right ..⟩

theorem clipSum_le {a : ℕ → ℝ} (h : Summable a) (ha : ∀ i, 0 ≤ a i) (k : ℕ) :
    clipSum k a ≤ ∑' i, a i :=
  (min_le_left ..).trans (h.sum_le_tsum (range k) (fun i _ => ha i))

def rankCost (s : ℝ) (n : ℕ) (f : ℝ → ℝ) (ω : Ω) (i : ℕ) : ℝ :=
  terminal s n ω i 0 ^ 2 * f (share s n ω i)

theorem rankCost_meas (s : ℝ) (n : ℕ) {f : ℝ → ℝ} (hf : Measurable f) (i : ℕ) :
    Measurable (fun ω => rankCost s n f ω i) :=
  (((measurable_pi_apply 0).comp (terminal_meas s n i)).pow_const 2).mul (hf.comp (share_meas ..))

def prefixCost (s : ℝ) (n k : ℕ) (f : ℝ → ℝ) (ω : Ω) :=
  clipSum k (rankCost s n f ω)

theorem prefixCost_meas (s : ℝ) (n k : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (prefixCost s n k f) :=
  (Finset.measurable_fun_sum _ fun i _ => rankCost_meas s n hf i).min measurable_const

def scaleFunction (θ : ℝ) (f : ℝ → ℝ) (u : unitInterval) := f (θ*u)

theorem scale_meas (θ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (scaleFunction θ f) := hf.comp (measurable_const.mul measurable_subtype_coe)

theorem weight_meas (K : ℝ) {f : unitInterval → ℝ} (hf : Measurable f) (i : ℕ) :
    Measurable (fun z => weighted K f z i) :=
  (wSq_measurable K i).mul ((hf.comp (part_meas i)).comp measurable_fst)

theorem clipWeight_meas (K : ℝ) {f : unitInterval → ℝ} (hf : Measurable f) (k : ℕ) :
    Measurable (fun z => clipSum k (weighted K f z)) :=
  (Finset.measurable_fun_sum _ fun i _ => weight_meas K hf i).min measurable_const

theorem RankedEnds.prefix {s K : ℝ} (h : RankedEnds s K) (k : ℕ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) (hg : Continuous g) :
    Tendsto (fun n => ∫ ω, g (prefixCost s n k f ω) ∂law 3 s) atTop
      (𝓝 (∫ z, g (clipSum k (weighted K (scaleFunction (theta 3 s) f) z)) ∂target)) := by
  let H := fun z : Fin k → ℝ × R3 => min (∑ i, (z i).2 0 ^ 2 * f (z i).1) (k:ℝ)
  have ch : Continuous H := by unfold H; fun_prop
  have bh (z) : H z ∈ Set.Icc (0:ℝ) k :=
    ⟨le_min (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (hp _)) (Nat.cast_nonneg _),
      min_le_right ..⟩
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (hg.norm.continuousOn
    (s := Set.Icc (0:ℝ) k))
  let G : C((Fin k → ℝ × R3), ℝ) := ⟨fun z => g (H z),hg.comp ch⟩
  have b (z) : ‖G z‖ ≤ C := hC (Set.mem_image_of_mem _ (bh z))
  let φ := BoundedContinuousFunction.mkOfBound G (C+C) (fun x y =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (b x) (b y)))
  have a := h k φ
  simp only [prefixCost,clipSum,Finset.sum_range]
  exact a

theorem clipWeight_mean {K : ℝ} (hK : 0 ≤ K) {f : unitInterval → ℝ} (hf : Measurable f)
    (hb : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun k => ∫ z, clipSum k (weighted K f z) ∂target) atTop
      (𝓝 (K*∫ t : unitInterval, (1-(t:ℝ))*f t)) := by
  have p (i : ℕ) (z) : 0 ≤ weighted K f z i := mul_nonneg (wSq_nonneg ..) (hb _).1
  have a := (positive_sum (fun i => (weighted_term hK hf hb i).1) p
    (weighted_sum hK hf hb).summable).1
  obtain ⟨b,c⟩ := weighted_mean hK hf hb
  rw [← c]
  refine tendsto_integral_of_dominated_convergence _ (fun k =>
    (clipWeight_meas K hf k).aestronglyMeasurable) b ?_ (a.mono fun z hz => clipSum_tendsto hz)
  intro k
  filter_upwards [a] with z hz
  rw [Real.norm_of_nonneg (clipSum_bounds (fun i => p i z) k).1]
  exact clipSum_le hz (fun i => p i z) k

end PD3
