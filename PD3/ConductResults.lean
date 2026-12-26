module

public import PD3.ConductMean
public import PD3.PinTwo

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Current MeshLift
namespace Gap.Conduct
open Gap Gap.Wind Marks Pin
set_option synthInstance.maxSize 512
variable {s K p Q : ℝ} {n d m M : ℕ}

theorem positive_windows :
    ∀ᶠ s : ℝ in atTop, ∃ c : ℝ, 0 < c ∧
      (∀ᶠ n in atTop, c ≤ Marks.coeff s n ∧ c^2 ≤ ProbabilityTheory.variance (Phi s n) (law 3 s)) ∧
      ∀ a b : ℝ, 0 < a → a < b → b < 1 →
        (∀ᶠ n in atTop, c * windowFactor a b ≤ ∫ ω, PD3.window s a b n ω ∂law 3 s) ∧
        LogNegligible (fun n => (∫ ω, PD3.window s a b n ω ∂law 3 s) / Marks.coeff s n -
          windowFactor a b) := by
  filter_upwards [two_scales,Marks.window_negligible,fluctuation_lower]
    with s t e h
  obtain ⟨u,p,w,_⟩ := t
  have i : Polylog (fun n => (Marks.coeff s n)⁻¹) := by
    refine (slow_const u⁻¹).mono ?_
    filter_upwards [w] with n j
    rw [abs_of_pos (inv_pos.mpr (p.trans_le j))]
    simpa only [one_div] using one_div_le_one_div_of_le p j
  refine ⟨u/2,half_pos p,?_,?_⟩
  · filter_upwards [w,h 0 (u^2) (by positivity)] with n j k
    rw [pow_zero,one_mul] at k
    refine ⟨(half_le_self p.le).trans j,?_⟩
    linarith only [k,pow_le_pow_left₀ p.le j 2,sq_nonneg u]
  intro a b x y z
  have g := e a b x y.le z
  constructor
  · have v := windowFactor_pos y z
    filter_upwards [w,g.limit.eventually (le_mem_nhds
      (show -(u * windowFactor a b / 2) < 0 by exact neg_lt_zero.mpr (by positivity)))] with n j k
    change _ ≤ (∫ ω, PD3.window s a b n ω ∂law 3 s) - Marks.coeff s n * windowFactor a b at k
    linarith only [k,mul_le_mul_of_nonneg_right j v.le]
  refine (g.mul_right i).congr ?_
  filter_upwards [w] with n j
  have u₁ := (p.trans_le j).ne'
  change (((∫ ω, PD3.window s a b n ω ∂law 3 s) - Marks.coeff s n * windowFactor a b) * (Marks.coeff s n)⁻¹) = _
  rw [sub_mul,mul_comm (Marks.coeff s n),mul_inv_cancel_right₀ u₁,div_eq_mul_inv]

theorem positive_criteria :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ,
      (WidePin s K → 0 < K) ∧ (BernConcentration s K → 0 < K) ∧
      (WindingLimit s K ↔ BernConcentration s K) ∧
      ((Joint s K ∧ WindingLimit s K) ↔ Pin.TwoPins s K) ∧
      (Conclusions s K ↔ WidePin s K ∧ Pin.TwoPins s K) := by
  filter_upwards [two_scales,Pin.two_conditions,Pin.two_paths,bern_iff_moments,
    scalar_criterion,eventually_gt_atTop 0] with s f v w z j h K
  obtain ⟨u,p,e,_,t,_⟩ := f
  have a : WidePin s K → 0 < K := fun y => p.trans_le (ge_of_tendsto y t)
  have b : Tendsto (Marks.coeff s) atTop (𝓝 K) → 0 < K := fun y => p.trans_le (ge_of_tendsto y e)
  have c : BernConcentration s K → 0 < K := fun y => b ((z K).mp y).1
  have d : WindingLimit s K → 0 < K := fun y => b y.coeff_limit
  refine ⟨a,c,⟨fun y => ((j K (d y).le).1.mp y),fun y => (j K (c y).le).1.mpr y⟩,?_,?_⟩
  · exact ⟨fun y => (w K (d y.2).le).mp y,
      fun y => (w K (c ((Pin.two_iff h K).mp y).1).le).mpr y⟩
  rw [v]
  exact ⟨And.right,fun y => ⟨a y.1,y⟩⟩

theorem reduction :
    StrongTheorem ↔ ∀ᶠ s : ℝ in atTop, ∃ K : ℝ, WidePin s K ∧ Pin.TwoPins s K := by
  rw [Pin.two_reduction]
  constructor
  · intro h
    filter_upwards [h] with s u
    obtain ⟨K,_,v⟩ := u
    exact ⟨K,v⟩
  intro h
  filter_upwards [h,positive_criteria] with s u t
  obtain ⟨K,y⟩ := u
  exact ⟨K,(t K).1 y.1,y⟩

end Gap.Conduct

end PD3
