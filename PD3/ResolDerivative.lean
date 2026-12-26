module

public import PD3.ResolMass
public import PD3.ResolGauge
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route
namespace Current
namespace Resol
open Damped
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {P A : Finset S} {x y z : S} {r t a b : ℝ}

open scoped Topology
variable (h : Grounded c p P) (hr : 0 < r)
include h hr

theorem continuous (A : Finset S) (x y : S) :
    ContinuousAt (fun t => kernel c p P A t x y) r := by
  let C := ∑ z ∈ A, kernel c p P A r x z * kernel c p P A 0 z y
  have d : Tendsto (fun t => |t-r| *C) (𝓝 r) (𝓝 0) := by
    simpa using ((show Tendsto id (𝓝 r) (𝓝 r) from tendsto_id).sub_const r).abs.mul_const C
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [d.eventually (gt_mem_nhds e),le_mem_nhds hr] with t w ht
  rw [Real.dist_eq,abs_sub_comm,two_rates h hr.le A ht,abs_mul,abs_of_nonneg
    (show 0 ≤ ∑ z ∈ A, kernel c p P A r x z * kernel c p P A t z y from
      sum_nonneg fun z _ => mul_nonneg (nonneg h hr.le A x z) (nonneg h ht A z y))]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (kernel_le h le_rfl ht subset_rfl z y)
      (nonneg h hr.le A x z)) (abs_nonneg _)) w

theorem deriv_kernel (A : Finset S) (x y : S) :
    HasDerivAt (fun t => kernel c p P A t x y)
      (-(∑ z ∈ A, kernel c p P A r x z * kernel c p P A r z y)) r := by
  rw [hasDerivAt_iff_tendsto_slope]
  have d := (tendsto_finsetSum A (fun z _ =>
    (continuous h hr A z y).tendsto.const_mul (kernel c p P A r x z))).neg
  refine (d.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (le_mem_nhds hr)] with t neq ht
  rw [slope_def_field]
  change _ = (kernel c p P A t x y - kernel c p P A r x y)/(t-r)
  rw [← neg_sub, two_rates h hr.le A ht, neg_div,mul_div_cancel_left₀ _ (sub_ne_zero.mpr neq)]


theorem deriv_trace (A : Finset S) (f : S → S → ℝ) :
    HasDerivAt (fun t => traceWith c p f (kernel c p P A t))
      (-(∑ z ∈ A, route c p P A r z f)) r := by
  have d := HasDerivAt.fun_sum (u := univ) fun (w : G → Bool) _ =>
    (HasDerivAt.fun_sum (u := univ) fun (x : S) _ =>
      (deriv_kernel h hr A (c.perm w x) x).const_mul (row c f w x)).const_mul
        ((joint p).mass w)
  refine d.congr_deriv ?_
  simp only [mul_neg,sum_neg_distrib,mul_sum,route,Law.E,row,neg_inj]
  rw [sum_comm, sum_comm (s := A)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => by ring


theorem trace_mean (A : Finset S) (f : S → S → ℝ) (u : r < t) :
    ∃ a ∈ Set.Ioo r t,
      traceWith c p f (kernel c p P A r) - traceWith c p f (kernel c p P A t) =
        (Real.log t - Real.log r) * slope c p P A a f := by
  have d := fun v (l : r ≤ v) => deriv_trace h (hr.trans_le l) A f
  have e := fun v (l : r ≤ v) => Real.hasDerivAt_log (hr.trans_le l).ne'
  obtain ⟨a,ha,b⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun v => traceWith c p f (kernel c p P A v))
    (fun v => -(∑ z ∈ A, route c p P A v z f)) u
    (fun v hv => (d v hv.1).continuousAt.continuousWithinAt)
    (fun v hv => d v hv.1.le) Real.log (fun v => v⁻¹)
    (fun v hv => (e v hv.1).continuousAt.continuousWithinAt)
    (fun v hv => e v hv.1.le)
  refine ⟨a,ha,?_⟩
  rw [mul_neg,← div_eq_mul_inv] at b
  rw [← neg_sub,← (eq_div_iff (hr.trans ha.1).ne').mp b]
  unfold slope
  ring

end Resol
end Current

end PD3
