module

public import PD3.TravelTail
public import PD3.Nesting
public import PD3.Concentration

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

/-- A bound uniform in the cut and valid for the *same* clock histories. -/
theorem lattice_error {s : ℝ} (hs : 0 < s) (n k r : ℕ) (hr : 0 < r) :
    |torusTail 3 s k n - latticeTail 3 s k| ≤
      ((k:ℝ) / side n)^r * (4^r * r.factorial * jumpExp s) := by
  let A : Set Ω := {ω | Long (box s n ω) 0 k}
  let B : Set Ω := {ω | Long (lattice s ω) 0 k}
  have a : A ⊆ B ∪ escaped s n k := by
    intro ω h
    rcases le_or_gt (2 * travel s n k ω) n with e|e
    · exact .inl ((coupled_long e).mp h)
    exact .inr e
  have b : B ⊆ A ∪ escaped s n k := by
    intro ω h
    rcases le_or_gt (2 * travel s n k ω) n with e|e
    · exact .inl ((coupled_long e).mpr h)
    exact .inr e
  refine le_trans ?_ (escape_bound hs n k r hr)
  change |(law 3 s).real A - (law 3 s).real B| ≤ _
  rw [abs_le]
  have i := (measureReal_mono (μ := law 3 s) a).trans (measureReal_union_le _ _)
  have j := (measureReal_mono (μ := law 3 s) b).trans (measureReal_union_le _ _)
  constructor <;> linarith

def smallSide (t : ℕ → ℕ) : Prop :=
  Tendsto (fun n => (t n:ℝ) / side n) atTop (𝓝 0)

theorem growing_tail {s : ℝ} (hs : 0 < s) {t : ℕ → ℕ} (ht : smallSide t)
    (hdiv : Tendsto t atTop atTop) :
    Tendsto (fun n => torusTail 3 s (t n) n) atTop (𝓝 (theta 3 s)) := by
  have l := (cutoff_limit (dim := 3) s).comp hdiv
  have u := ht.mul_const (4 * jumpExp s)
  rw [zero_mul] at u
  have e : Tendsto (fun n => torusTail 3 s (t n) n - latticeTail 3 s (t n)) atTop
      (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => by
      simpa using lattice_error hs n (t n) 1 (by decide)) u
  simpa [Function.comp_def] using e.add l

theorem variance_shrinks (s : ℝ) {t : ℕ → ℕ} (ht : smallSide t) :
    Tendsto (fun n => 12*s*(t n:ℝ)^2 / V n) atTop (𝓝 0) := by
  have a := ((ht.pow 2).mul inv_side_limit).const_mul (12*s)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at a
  refine a.congr' (Eventually.of_forall fun n => ?_)
  simp only [V,volumeN,Nat.cast_pow,div_pow]
  ring

theorem growing_L2 {s : ℝ} (hs : 0 < s) {t : ℕ → ℕ} (ht : smallSide t)
    (hdiv : Tendsto t atTop atTop) :
    Tendsto (fun n => ∫ ω : Ω, (longFraction n (box s n ω) (t n)-theta 3 s)^2 ∂law 3 s)
      atTop (𝓝 0) := by
  have a := growing_tail hs ht hdiv
  have b := (variance_shrinks s ht).add ((a.sub_const (theta 3 s)).pow 2)
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at b
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) b
  let F := fun ω : Ω => longFraction n (box s n ω) (t n)
  have i : Integrable F (law 3 s) := (mass_expectation (dim := 3) s n (t n)).1
  have j : Integrable (fun ω => F ω ^ 2) (law 3 s) := (long_square s n (t n)).1
  have e : (fun ω => (F ω - theta 3 s)^2) =
      (fun ω => F ω ^ 2 - 2*theta 3 s * F ω + (theta 3 s)^2) := by ext; ring
  change (∫ ω, (F ω-theta 3 s)^2 ∂law 3 s) ≤ _
  rw [e,integral_add (f := fun ω => F ω^2 - 2*theta 3 s * F ω)
    (j.sub (i.const_mul _)) (integrable_const _),
    integral_sub j (i.const_mul (2*theta 3 s)),integral_const_mul,integral_const,
    probReal_univ,one_smul]
  unfold F
  rw [(mass_expectation (dim := 3) s n (t n)).2]
  linarith only [long_variance hs n (t n)]

theorem mass_middle_iff {s : ℝ} (hs : 0 < s) {t : ℕ → ℕ} (ht : smallSide t)
    (hdiv : Tendsto t atTop atTop) :
    Tendsto (fun n => Nm s n / V n) atTop (𝓝 (theta 3 s)) ↔
    Tendsto (fun n => torusTail 3 s (t n) n - torusTail 3 s (square n) n) atTop (𝓝 0) := by
  have a := inv_side_limit.add (growing_tail hs ht hdiv)
  rw [zero_add] at a
  constructor
  · intro h
    have b := a.sub h
    rw [sub_self] at b
    simp_rw [Nm_eq,add_sub_add_left_eq_sub] at b
    exact b
  intro h
  have b := a.sub h
  rw [sub_zero] at b
  exact b.congr' (Eventually.of_forall fun n => by dsimp only; rw [Nm_eq]; ring)

end PD3
