module

public import PD3.Descending
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

open ProbabilityTheory

def rest (u : Sticks) : Sticks := fun i => u (i+1)

theorem measurable_rest : Measurable rest :=
  Measurable.of_eval fun i => measurable_pi_apply (i+1)

theorem rest_map : sticks.map rest = sticks :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => (volume : Measure unitInterval))
    (f := Nat.succ) Nat.succ_injective

theorem stick_independent : iIndepFun (fun i (u : Sticks) => u i) sticks :=
  iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure unitInterval))
    (X := fun _ t => t) (fun _ => measurable_id)

theorem head_rest : IndepFun (fun u : Sticks => u 0) rest sticks := by
  have h := stick_independent.indepFun_set {0} (Set.Ioi 0)
    (by simp) (fun i => measurable_pi_apply _)
  exact h.comp (measurable_pi_apply (⟨0,by simp⟩ : ({0} : Set ℕ)))
    (show Measurable (fun f : (Set.Ioi (0:ℕ)) → unitInterval =>
      fun i : ℕ => f ⟨i+1,Nat.succ_pos _⟩) from Measurable.of_eval fun _i => measurable_pi_apply _)

theorem split_sticks :
    sticks.map (fun u : Sticks => (u 0, rest u)) = (volume : Measure unitInterval).prod sticks := by
  rw [head_rest.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    measurable_rest.aemeasurable,rest_map]
  exact congrArg (fun m : Measure unitInterval => m.prod sticks)
    (Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure unitInterval)) 0)

theorem head_expect (f : unitInterval → ℝ) (hf : Measurable f) :
    (∫ u, f (u 0) ∂sticks) = ∫ x : unitInterval, f x := by
  rw [← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable,
    sticks,Measure.infinitePi_map_eval]

theorem split_expect (f : unitInterval → ℝ) (g : Sticks → ℝ) (hf : Measurable f)
    (hg : Measurable g) :
    (∫ u, f (u 0) * g (rest u) ∂sticks) =
      (∫ x : unitInterval, f x) * ∫ u, g u ∂sticks := by
  let F (z : unitInterval × Sticks) := f z.1 * g z.2
  have m : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [← integral_prod_mul,← split_sticks]
  exact (integral_map (((measurable_pi_apply _).prodMk measurable_rest).aemeasurable)
    m.aestronglyMeasurable).symm

theorem uniform_pow (k : ℕ) : (∫ t : unitInterval, (t:ℝ) ^ k) = 1 / ((k:ℝ)+1) := by
  rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
    (fun x => x ^ k)]
  change (∫ x in Set.Icc (0:ℝ) 1, x ^ k) = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num),integral_pow]
  simp

theorem uniform_residual_pow (k : ℕ) :
    (∫ t : unitInterval, (1 - (t:ℝ)) ^ k) = 1 / ((k:ℝ)+1) := by
  refine Eq.trans ?_ (uniform_pow k)
  exact unitInterval.measurePreserving_symm.integral_comp
    unitInterval.symmMeasurableEquiv.measurableEmbedding (fun t => (t:ℝ)^k)

theorem remainder_rest (u : Sticks) (j : ℕ) :
    remainder u (j+1) = (1 - (u 0:ℝ)) * remainder (rest u) j := by
  induction j with
  | zero => simp [remainder_succ,remainder_zero]
  | succ j ih =>
    rw [remainder_succ,ih,remainder_succ,mul_assoc]
    rfl

theorem piece_rest (u : Sticks) (j : ℕ) :
    piece u (j+1) = (1 - (u 0:ℝ)) * piece (rest u) j := by
  rw [piece,remainder_rest,piece,mul_assoc]
  rfl

theorem piece_first (u : Sticks) : piece u 0 = (u 0:ℝ) := by simp [piece,remainder_zero]

end PD3
