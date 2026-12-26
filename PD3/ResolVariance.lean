module

public import PD3.ResolDerivative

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

variable {Ω : Type} [Fintype Ω] (μ : Law Ω)

/-- Variance under a finite law. No regularity in the choice of centering is required. -/
def spread (f : Ω → ℝ) := μ.E fun w => (f w - μ.E f)^2

theorem spread_le (f : Ω → ℝ) (b : ℝ) :
    spread μ f ≤ μ.E fun w => (f w - b)^2 := by
  simp only [spread,sub_sq,Law.add,Law.sub,Law.const,Law.mul_const,Law.const_mul]
  linarith only [sq_nonneg (μ.E f - b)]

theorem spread_step {f g h : Ω → ℝ} {u : ℝ}
    (e : μ.E (fun w => (f w - μ.E f) * f w) - μ.E (fun w => (f w - μ.E f) * g w) =
    u * μ.E (fun w => (f w - μ.E f) * h w)) :
    spread μ f ≤ 2 * spread μ g + 2*u^2 * spread μ h := by
  let z (f : Ω → ℝ) (w : Ω) := f w - μ.E f
  have r (g) : μ.E (fun w => z f w * z g w) = μ.E (fun w => (f w - μ.E f) * g w) := by
    simp only [z,mul_sub,Law.sub,Law.mul_const,Law.const,sub_self,zero_mul,sub_zero]
  have a (x y t : ℝ) : 4*(x*y) + (4*u)*(x*t) ≤ 2*x^2 + 4*y^2 + 4*u^2*t^2 := by
    linarith only [sq_nonneg (x-2*y),
      sq_nonneg (x-2*u*t)]
  have k := μ.mono (fun w => a (z f w) (z g w) (z h w))
  rw [Law.add,Law.add,Law.add,Law.const_mul,Law.const_mul,Law.const_mul,Law.const_mul,
    Law.const_mul,r g,r h] at k
  have w := r f
  simp only [← sq] at w
  change μ.E (fun w => (z f w)^2) ≤ 2 * μ.E (fun w => (z g w)^2) +
    2*u^2 * μ.E (fun w => (z h w)^2)
  linarith only [k,w,e]


theorem spread_mean (F H : ℝ → Ω → ℝ) (hr : 0 < r) (u : r < t)
    (e : ∀ w, 0 < μ.mass w → ∀ x, 0 < x →
      HasDerivAt (fun a => F a w) (-(x⁻¹ * H x w)) x) :
    ∃ x ∈ Set.Ioo r t,
      spread μ (F r) ≤ 2 * spread μ (F t) +
        2*(Real.log t - Real.log r)^2 * spread μ (H x) := by
  let Z := fun w => F r w - μ.E (F r)
  let c := fun f : Ω → ℝ => μ.E (fun w => Z w * f w)
  have d (a) (l : r ≤ a) : HasDerivAt (fun x => c (F x)) (-(a⁻¹ * c (H a))) a := by
    have z (w : Ω) : HasDerivAt (fun x => μ.mass w * (Z w * F x w))
        (μ.mass w * (Z w * (-(a⁻¹ * H a w)))) a := by
      by_cases q : 0 < μ.mass w
      · exact ((e w q a (hr.trans_le l)).const_mul (Z w)).const_mul _
      simp only [le_antisymm (le_of_not_gt q) (μ.nonneg w),zero_mul]
      exact hasDerivAt_const _ _
    refine (HasDerivAt.fun_sum (u := univ) fun w _ => z w).congr_deriv ?_
    simp only [c,Law.E,mul_sum,← sum_neg_distrib]
    exact sum_congr rfl fun w _ => by ring
  have y := fun v (l : r ≤ v) => Real.hasDerivAt_log (hr.trans_le l).ne'
  obtain ⟨a,ha,b⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun x => c (F x))
    (fun x => -(x⁻¹ * c (H x))) u
    (fun v hv => (d v hv.1).continuousAt.continuousWithinAt)
    (fun v hv => d v hv.1.le) Real.log (fun v => v⁻¹)
    (fun v hv => (y v hv.1).continuousAt.continuousWithinAt)
    (fun v hv => y v hv.1.le)
  refine ⟨a,ha,spread_step μ ?_⟩
  change c (F r) - c (F t) = _ * c (H a)
  apply mul_left_cancel₀ (inv_ne_zero (hr.trans ha.1).ne')
  linarith only [b]



theorem spread_add (f g : Ω → ℝ) (b : ℝ) :
    spread μ (fun w => f w + g w) ≤ 2 * spread μ f + 2 * μ.E (fun w => (g w - b)^2) := by
  apply (spread_le μ _ (μ.E f + b)).trans
  rw [spread,← Law.const_mul,← Law.const_mul,← Law.add]
  exact μ.mono fun w => by linarith only [sq_nonneg (f w - μ.E f - (g w - b))]

theorem deriv_slope (h : Grounded c p P) (hr : 0 < r) (A : Finset S) (f : S → S → ℝ) :
    HasDerivAt (fun t => traceWith c p f (kernel c p P A t))
      (-(r⁻¹ * slope c p P A r f)) r := by
  rw [slope,inv_mul_cancel_left₀ hr.ne']
  exact deriv_trace h hr A f

theorem trace_spread (c : Ω → Wiring S G) (p : Ω → G → Law Bool)
    (P A : Ω → Finset S) (f : Ω → S → S → ℝ)
    (h : ∀ w, 0 < μ.mass w → Grounded (c w) (p w) (P w))
    (hr : 0 < r) (u : r < t) :
    let F := fun a w => traceWith (c w) (p w) (f w) (kernel (c w) (p w) (P w) (A w) a)
    let H := fun a w => slope (c w) (p w) (P w) (A w) a (f w)
    ∃ x ∈ Set.Ioo r t,
      spread μ (F r) ≤ 2 * μ.E (fun w => (F t w)^2) +
        2*(Real.log t - Real.log r)^2 * spread μ (H x) := by
  intro F H
  obtain ⟨x,i,e⟩ := spread_mean μ F H hr u (fun w hw _ a => deriv_slope (h w hw) a _ _)
  have l := spread_le μ (F t) 0
  simp only [sub_zero] at l
  exact ⟨x,i,e.trans (add_le_add (mul_le_mul_of_nonneg_left l (by norm_num)) le_rfl)⟩


end Resol
end Current

end PD3
