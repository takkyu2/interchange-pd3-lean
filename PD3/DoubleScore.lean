module

public import PD3.GramBasis

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Detect
open Real Stein Marks Blocks VectorOrder Gap Gap.Wind
variable {θ K c s : ℝ} {v w : R3} {k n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {S : Finset I} {ρ : Equiv.Perm I} {b : I → R3}


variable {d e : Fin 3} {x : I → ℝ}

theorem basis_mean (s K : ℝ) (n r : ℕ) (v w : R3) :
    avg s n r (gauge (I := I) K v w) ≤
      matrixSize v w * avg s n r (gaugeSum (I := I) K unitVec) := by
  unfold avg
  rw [← integral_const_mul]
  refine integral_mono (xRead_int (gauge_small K v w) s n r)
    ((gauge_read s K n r unitVec).1.const_mul _) ?_
  intro ω
  simp only [xRead,← Law.const_mul]
  exact Law.mono _ fun _ => basis_cost ..

theorem gram_basis (hs : 0 < s)
    (a : Calibrated s K R (unitVec 0) (unitVec 0))
    (b : Calibrated s K R (unitVec 0) (unitVec 1)) : GramLimit s K R := by
  intro v w
  filter_upwards [gauge_limit (all_entries hs a b)] with q z
  have y := z.const_mul (matrixSize v w)
  rw [mul_zero] at y
  exact squeeze_zero (fun _ => integral_nonneg fun _ => (gauge_read_unit ..).1)
    (fun n => basis_mean s K n (R n) v w) y

theorem gram_polar (hs : 0 < s)
    (a : Calibrated s K R (unitVec 0) (unitVec 0))
    (b : Calibrated s K R (unitVec 0 + unitVec 1) (unitVec 0 + unitVec 1)) :
    GramLimit s K R :=
  gram_basis hs a (calibrated_cross a (by simpa only [Axis.first] using turn_entries hs 1 a) b)

def observedScore (s K : ℝ) (v : R3) (n : ℕ) :=
  ∫ ω, visible s (strength K v) v n ω ∂law 3 s

/-- One bounded scalar contrast, composed of an axial and a diagonal projection. -/
def Score (s K : ℝ) :=
  Tendsto (fun n => observedScore s K (unitVec 0) n +
    observedScore s K (unitVec 0 + unitVec 1) n) atTop (𝓝 0)

theorem near_positive (p : 0 < theta 3 s) (h : Ranked s) (u : admissible m R)
    (B : BatchSmall (fun q => budgetAvg s R (logRank q)))
    (g : EmpiricalLaw s R) (K : ℝ) (v : R3) :
    ∃ f : ℕ → ℝ, (∀ n, 0 ≤ f n) ∧
      Tendsto (fun n => observedScore s K v n - f n) atTop (𝓝 0) := by
  obtain ⟨q,z⟩ := (visible_loss p h u B g (strength K v) v).exists
  refine ⟨_,?_,z⟩
  exact fun n => integral_nonneg fun ω => Law.nonneg_E _ fun _ =>
    div_nonneg (sq_nonneg _) (by norm_num)

theorem Score.tests (y : Score s K) (p : 0 < theta 3 s) (h : Ranked s)
    (u : admissible m R) (B : BatchSmall (fun q => budgetAvg s R (logRank q)))
    (g : EmpiricalLaw s R) :
    Match s K (unitVec 0) ∧ Match s K (unitVec 0 + unitVec 1) := by
  obtain ⟨f,hf,a⟩ := near_positive p h u B g K (unitVec 0)
  obtain ⟨k,hk,b⟩ := near_positive p h u B g K (unitVec 0 + unitVec 1)
  unfold Score at y
  have t := y.sub (a.add b)
  simp only [add_sub_add_comm,sub_sub_cancel,zero_add,sub_zero] at t
  have v := squeeze_zero hf (fun n => le_add_of_nonneg_right (hk n)) t
  have w := squeeze_zero hk (fun n => le_add_of_nonneg_left (hf n)) t
  unfold Match
  exact ⟨by simpa only [sub_add_cancel,zero_add,observedScore] using a.add v,
    by simpa only [sub_add_cancel,zero_add,observedScore] using b.add w⟩

theorem Top.score (t : Top s K) (h : 0 ≤ K) (p : 0 < theta 3 s) : Score s K := by
  have a := t.match_test h p (unitVec 0)
  have b := t.match_test h p (unitVec 0 + unitVec 1)
  unfold Match at a b
  simpa only [Score,observedScore,zero_add] using a.add b

end Detect

end PD3
