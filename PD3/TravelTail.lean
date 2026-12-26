module

public import PD3.Travel
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real

theorem average_exp (a : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    exp ((∑ i ∈ range k, a i) / k) ≤ (∑ i ∈ range k, exp (a i)) / k := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have h := convexOn_exp.map_sum_le (w := fun _ => (k:ℝ)⁻¹) (p := a)
    (t := range k) (fun _ _ => by positivity) (by simp [kp.ne']) (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul,← mul_sum,div_eq_inv_mul] using h

theorem travel_cast (s : ℝ) (n k : ℕ) : Measurable (fun ω => (travel s n k ω:ℝ)) :=
  (measurable_of_countable (fun m : ℕ => (m:ℝ))).comp (travel_meas s n k)

def jumpExp (s : ℝ) := exp (6*s*(exp 1-1))

/-- The bound uses convexity. It does not factor an expectation across periods. -/
theorem travel_mgf {s : ℝ} (hs : 0 < s) (n : ℕ) {k : ℕ} (hk : 0 < k) (u : ℝ) :
    Integrable (fun ω => exp (u * (travel s n k ω:ℝ) / k)) (law 3 s) ∧
    (∫ ω, exp (u * (travel s n k ω:ℝ) / k) ∂law 3 s) ≤ exp (6*s*(exp u-1)) := by
  let f := fun ω : Ω => exp (u * (travel s n k ω:ℝ) / k)
  let g := fun j (ω : Ω) => exp (u * (legMoves s n ω j:ℝ))
  let G := fun ω => (∑ j ∈ range k, g j ω) / k
  have e (ω) : f ω ≤ G ω := by
    dsimp only [f,G,g,travel]
    rw [Nat.cast_sum,mul_sum]
    exact average_exp _ hk
  have a (j) : Integrable (g j) (law 3 s) := (moves_mgf hs n j u).1
  have b : Integrable G (law 3 s) :=
    (integrable_finsetSum _ (fun j _ => a j)).div_const _
  have c : Measurable f :=
    ((measurable_const.mul (travel_cast s n k)).div_const _).exp
  have i := b.mono' c.aestronglyMeasurable (Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (show 0 ≤ f ω from (exp_pos _).le)]; exact e ω)
  refine ⟨i,(integral_mono i b e).trans_eq ?_⟩
  have kp : (k:ℝ) ≠ 0 := by positivity
  unfold G
  rw [integral_div,integral_finsetSum _ (fun j _ => a j)]
  unfold g
  simp_rw [fun j => (moves_mgf hs n j u).2]
  simp [kp]

theorem travel_moments {s : ℝ} (hs : 0 < s) (n k r : ℕ) (hr : 0 < r) :
    Integrable (fun ω => (travel s n k ω:ℝ)^r) (law 3 s) ∧
    (∫ ω, (travel s n k ω:ℝ)^r ∂law 3 s) ≤
      (k:ℝ)^r * (r.factorial * jumpExp s) := by
  by_cases hk : k = 0
  · simp [hk,travel,zero_pow hr.ne']
  have kp : (0:ℝ) < k := by positivity
  obtain ⟨a,b⟩ := travel_mgf hs n (Nat.pos_of_ne_zero hk) 1
  simp only [one_mul] at a b
  have g := (a.const_mul (r.factorial:ℝ)).const_mul ((k:ℝ)^r)
  have h (ω : Ω) : (travel s n k ω:ℝ)^r ≤ (k:ℝ)^r * (r.factorial *
      exp ((travel s n k ω:ℝ)/k)) := by
    have q := pow_div_factorial_le_exp ((travel s n k ω:ℝ)/k) (by positivity) r
    rw [div_pow,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at q
    exact q.trans_eq (by ring)
  have hi := g.mono' ((travel_cast s n k).pow_const r).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact h ω)
  refine ⟨hi,(integral_mono hi g h).trans ?_⟩
  rw [integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)

def escaped (s : ℝ) (n k : ℕ) : Set Ω := {ω | n < 2 * travel s n k ω}

theorem escaped_meas (s : ℝ) (n k : ℕ) : MeasurableSet (escaped s n k) :=
  measurableSet_lt measurable_const (measurable_const.mul (travel_meas s n k))

theorem escape_bound {s : ℝ} (hs : 0 < s) (n k r : ℕ) (hr : 0 < r) :
    (law 3 s).real (escaped s n k) ≤
      ((k:ℝ) / side n)^r * (4^r * r.factorial * jumpExp s) := by
  obtain ⟨a,b⟩ := travel_moments hs n k r hr
  have l : (0:ℝ) < side n := by unfold side; positivity
  have sub : escaped s n k ⊆ {ω | ((side n:ℝ)/4)^r ≤ (travel s n k ω:ℝ)^r} := by
    intro ω h
    change ((side n:ℝ)/4)^r ≤ (travel s n k ω:ℝ)^r
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<4)]
    change n < 2 * travel s n k ω at h
    unfold side
    exact_mod_cast (show n+3 ≤ travel s n k ω * 4 by omega)
  refine (measureReal_mono sub).trans ?_
  have c := (mul_meas_ge_le_integral_of_nonneg (f := fun ω => (travel s n k ω:ℝ)^r)
    (Eventually.of_forall fun _ => by positivity)
    a (((side n:ℝ)/4)^r)).trans b
  apply le_of_mul_le_mul_left _ (show 0 < ((side n:ℝ)/4)^r by positivity)
  refine c.trans_eq ?_
  rw [div_pow,div_pow]
  field_simp

end PD3
