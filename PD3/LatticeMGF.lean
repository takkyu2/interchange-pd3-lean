module

public import PD3.StationaryLimit
public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open ProbabilityTheory Real
variable {s : ℝ}

theorem exp_coord (u : ℝ) (d : Fin 3) (x : Loc) :
    ‖exp (u * (x d:ℝ))‖ ≤ exp (|u| * radius x) := by
  rw [norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (coord_radius _ _) (abs_nonneg _)

theorem lattice_expSet (hs : 0 < s) (k : ℕ) (d : Fin 3) :
    integrableExpSet (latX s k d) (law 3 s) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro u
  obtain ⟨B,h,b⟩ := path_domination hs k (abs_nonneg u)
  exact h.mono' ((measurable_const.mul (latX_meas s k d)).exp).aestronglyMeasurable
    (b.mono fun _ h => (exp_coord u d _).trans h.1)

theorem mgf_limit (hs : 0 < s) (k : ℕ) (d : Fin 3) (u : ℝ) :
    Tendsto (fun n => mgf (boxX s n k d) (law 3 s) u) atTop
      (𝓝 (mgf (latX s k d) (law 3 s) u)) := by
  obtain ⟨B,h,b⟩ := path_domination hs k (abs_nonneg u)
  exact tendsto_integral_of_dominated_convergence B (fun n =>
    ((measurable_const.mul (boxX_meas s n k d)).exp).aestronglyMeasurable) h
    (fun n => b.mono fun _ h => (exp_coord u d _).trans (h.2 n))
    ((latX_agree hs k d).mono fun _ he => tendsto_const_nhds.congr'
      (he.mono fun _ h => congrArg (fun y => exp (u*y)) h.symm))

theorem lattice_mgf (hs : 0 < s) (d : Fin 3) :
    mgf (latX s 1 d) (law 3 s) = fun t => exp (s*(exp t + exp (-t) - 2)) := by
  funext t
  apply tendsto_nhds_unique (mgf_limit hs 1 d t)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  simpa [mgf,boxX,S] using (leg_mgf hs n d t (center_mem n)).2.symm

theorem lattice_one_second (hs : 0 < s) (d : Fin 3) :
    (∫ ω, latX s 1 d ω ^ 2 ∂law 3 s) = 2*s := by
  let f := fun t : ℝ => exp (s*(exp t + exp (-t) - 2))
  let g := fun t : ℝ => s*(exp t - exp (-t))
  have a (t : ℝ) : HasDerivAt f (f t * g t) t := by
    convert ((((Real.hasDerivAt_exp t).add (hasDerivAt_id' t).neg.exp).sub_const 2).const_mul
      s).exp using 1
    dsimp only [f,g,Pi.add_apply,Pi.neg_apply]
    ring
  have b : HasDerivAt g (2*s) 0 := by
    convert (((Real.hasDerivAt_exp 0).sub (hasDerivAt_id' (0:ℝ)).neg.exp).const_mul s) using 1
    simp
    ring
  have h := iteratedDeriv_mgf_zero (X := latX s 1 d) (μ := law 3 s)
    (by rw [lattice_expSet hs,interior_univ]; exact Set.mem_univ _) 2
  simp only [Pi.pow_apply,lattice_mgf hs,iteratedDeriv_succ,iteratedDeriv_zero] at h
  rw [← h]
  change deriv (deriv f) 0 = _
  rw [funext fun t => (a t).deriv]
  change deriv (f*g) 0 = _
  rw [((a 0).mul b).deriv]
  norm_num [g,f]

theorem raw_one_le (hs : 0 < s) : rawSecond s 1 ≤ 2*s :=
  (setIntegral_le_integral (latX_int hs 1 2 0) (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq
    (lattice_one_second hs 0)

end PD3
