module

public import PD3.Bridge
public import PD3.PDMoment

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

open ProbabilityTheory

theorem scalar_continuous (K : ℝ) (i : ℕ) (u : unitInterval) (d : Fin 3) :
    Continuous (fun z : (ℕ → ℝ) × Noise => coordinate K z.1 i u d z.2) := by
  simp only [coordinate_formula,incr,offset]
  fun_prop

theorem scalar_measurable (K : ℝ) (i : ℕ) (u : unitInterval) (d : Fin 3) :
    Measurable (fun z : Sticks × Noise => coordinate K (pd z.1) i u d z.2) :=
  (scalar_continuous K i u d).measurable.comp
    ((pd_measurable.comp measurable_fst).prodMk measurable_snd)

theorem limiting_measurable (θ K : ℝ) (k : ℕ) : Measurable (limiting θ K k) := by
  refine Measurable.of_eval fun i => Measurable.prodMk
    (measurable_const.mul ((measurable_pd_eval i.val).comp measurable_fst)) ?_
  exact ContinuousMap.measurable_iff_eval.mpr fun u =>
    Measurable.of_eval fun d => scalar_measurable K i.val u d

theorem wSq_measurable (K : ℝ) (i : ℕ) : Measurable (fun z => wSq K z i) :=
  (scalar_measurable K i 1 0).pow_const 2

theorem wSq_nonneg (K : ℝ) (z : Sticks × Noise) (i : ℕ) : 0 ≤ wSq K z i := sq_nonneg _

theorem phiInf_nonneg (K : ℝ) (z : Sticks × Noise) : 0 ≤ phiInf K z :=
  tsum_nonneg (wSq_nonneg K z)

theorem phiInf_measurable (K : ℝ) : Measurable (phiInf K) :=
  Measurable.tsum (fun i => wSq_measurable K i)

theorem joint_pair_gaussian (K : ℝ) {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (i j : ℕ) (u v : unitInterval) (d e : Fin 3) :
    HasGaussianLaw (fun w => (coordinate K p i u d w,coordinate K p j v e w)) wiener :=
  (process_gaussian K hp).hasGaussianLaw_prodMk (s := (i,u,d)) (t := (j,v,e))

theorem coordinate_gaussian (K : ℝ) {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (i : ℕ) (u : unitInterval) (d : Fin 3) :
    HasGaussianLaw (coordinate K p i u d) wiener :=
  (process_gaussian K hp).hasGaussianLaw_eval (i,u,d)

def endKernel (p : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (if i = j then p i else 0) - p i * p j

def marginal (p : ℕ → ℝ) (i : ℕ) : ℝ := p i - p i^2

theorem end_cov {K : ℝ} (hK : 0 ≤ K) {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (i j : ℕ) :
    covariance (coordinate K p i 1 0) (coordinate K p j 1 0) wiener = K*endKernel p i j := by
  rw [coordinate_cov hK hp hs]
  simp [cov,endKernel]

theorem end_var {K : ℝ} (hK : 0 ≤ K) {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (i : ℕ) :
    variance (coordinate K p i 1 0) wiener = K*marginal p i := by
  rw [← covariance_self (coordinate_gaussian K hp i 1 0).aemeasurable,end_cov hK hp hs]
  simp [endKernel,marginal,sq]

end PD3
