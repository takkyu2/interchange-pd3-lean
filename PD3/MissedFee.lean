module

public import PD3.Omitted

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind PD3.Dyadic
variable {s : ℝ} {k j n r m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {ω : Ω} {y : I → Point 3 n}

variable (I) in
theorem miss_gap (s : ℝ) (n r : ℕ) (ω : Ω) :
    |totalAt I s n r ω - missedAt I s n r ω| ≤
      (1+Fintype.card I:ℝ) * ((Fintype.card I:ℝ)^2 * crest s n ω + Phi s n ω) *
        failure I s n r ω := by
  rw [totalAt,missedAt,← Law.sub,failure,Law.prob,← Law.const_mul]
  refine abs_mean _ fun x => ?_
  by_cases d : defect (physical s n ω) x r
  · rw [ind_true d,mul_one]
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
    refine (add_le_add (T_bound ..) (omitted_bound ..)).trans ?_
    linarith only [Phi_nonneg s n ω,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) (mul_nonneg
        (sq_nonneg (Fintype.card I:ℝ)) (crest_nn s n ω))]
  rw [ind_false d,mul_zero,signed_exact d,show signedPart s n r ω x =
    -omitted s n r ω x by linarith [signed_zero s n r ω x],neg_sq,sub_self,abs_zero]

variable (I) in
theorem miss_sq (s : ℝ) (n r : ℕ) (ω : Ω) :
    (totalAt I s n r ω - missedAt I s n r ω)^2 ≤
      ((1+Fintype.card I:ℝ)^2 * limitCost s n (Fintype.card I) ω) * failure I s n r ω := by
  have a := pow_le_pow_left₀ (abs_nonneg _) (miss_gap I s n r ω) 2
  rw [sq_abs,mul_pow,mul_pow] at a
  obtain ⟨c,b⟩ := failure_range I s n r ω
  refine a.trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    (show failure I s n r ω ^ 2 ≤ failure I s n r ω by
      rw [pow_two]; exact mul_le_of_le_one_left c b) (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (cost_nn ..)))
  unfold limitCost
  nlinarith only [sq_nonneg ((Fintype.card I:ℝ)^2 * crest s n ω - Phi s n ω)]

theorem mean_miss_sq (hs : 0 < s) (n r m : ℕ) :
    (markTotal s n r m - missedCost s n r m)^2 ≤
      ((1+m:ℝ)^2 * (∫ ω, limitCost s n m ω ∂law 3 s)) *
        ∫ ω, failure (Fin m) s n r ω ∂law 3 s := by
  rw [markTotal,missedCost,← integral_sub (totalAt_int (Fin m) hs n r) (missedAt_int (Fin m) hs n r),
    ← integral_const_mul ((1+m:ℝ)^2)]
  refine TailEstimate.integrated ((cost_int hs n m).const_mul ((1+m:ℝ)^2)) (failure_int (Fin m) s n r)
    ((totalAt_int (Fin m) hs n r).sub (missedAt_int (Fin m) hs n r))
    (fun _ => mul_nonneg (sq_nonneg _) (cost_nn ..)) (fun _ => (failure_range ..).1)
    (fun ω => ?_)
  simpa only [Fintype.card_fin,Pi.sub_apply] using miss_sq (Fin m) s n r ω

theorem mean_miss_power :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → ∀ m : ℕ → ℕ,
      Polylog (fun n => (m n:ℝ)) →
      PowerDecay (fun n => markTotal s n (R n) (m n) - missedCost s n (R n) (m n)) := by
  filter_upwards [cost_slow,failure_decay,eventually_gt_atTop 0] with s c b hs
  intro k R z m u
  refine ((b k R z m u).prod ((((slow_const 1).add u).pow 2).mul (c m u))).sqrt.mono ?_
  filter_upwards with n
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact mean_miss_sq hs ..)

theorem tilted_omission :
    ∀ᶠ s : ℝ in atTop, ∃ (k : ℕ) (R : ℕ → ℕ), admissible k R ∧
      ∀ u, Polylog u → ∃ m : ℕ → ℕ, (∀ n, 0 < m n) ∧
        Polylog (fun n => (m n:ℝ)) ∧
        Tendsto (fun n => u n * (tiltCost s n - missedCost s n (R n) (m n))) atTop (𝓝 0) := by
  filter_upwards [track_total,mean_miss_power] with s y b
  obtain ⟨k,R,a,t⟩ := y
  refine ⟨k,R,a,?_⟩
  intro u z
  obtain ⟨m,p,g,h⟩ := t u z
  unfold TracksTotal at h
  refine ⟨m,p,g,?_⟩
  simpa only [← mul_add,sub_add_sub_cancel,zero_add] using h.add ((b k R a m g).prod z).limit

/-- No sample-dependent hypotheses: the extra term is the square of
the signed winding carried by cycles missed or cut out by sampling. -/
theorem window_omitted :
    ∀ᶠ s : ℝ in atTop, ∃ (k : ℕ) (R m : ℕ → ℕ), admissible k R ∧
      (∀ n, 0 < m n) ∧ Polylog (fun n => (m n:ℝ)) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
        Tendsto (fun n => windowError s a b n - missedCost s n (R n) (m n) * skew a b)
          atTop (𝓝 0)) ∧
      (FiniteWindow s ↔ Tendsto (fun n => missedCost s n (R n) (m n)) atTop (𝓝 0)) := by
  filter_upwards [tilted_omission,finite_window_iff,affine_window] with s h t l
  obtain ⟨k,R,a,z⟩ := h
  obtain ⟨m,p,g,y⟩ := z _ (slow_const 1)
  simp only [one_mul] at y
  refine ⟨k,R,m,a,p,g,?_,t.trans ⟨fun v => ?_,fun v => ?_⟩⟩
  · intro A B u q e
    have i := (l A B u q e).limit.add (y.mul_const (skew A B))
    rw [zero_mul,zero_add] at i
    exact i.congr fun _ => by ring
  · simpa only [sub_sub_cancel,sub_zero] using v.sub y
  simpa only [sub_add_cancel,add_zero] using y.add v

end Marks

end PD3
