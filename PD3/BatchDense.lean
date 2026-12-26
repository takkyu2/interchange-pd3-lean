module

public import PD3.PowerUnseen

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Gap Gap.Wind Pulse Pin TraceArc MarkedCurrent PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s C A H B : ℝ} {n r m k M : ℕ} {R : ℕ → ℕ} {u : ℕ → ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {ω : Ω}
  {W : Finset I → ℕ → ℝ}

open Real Contact Parts
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

theorem batch_void (m : ℕ) (U : Finset X) :
    (batch (Fin m) X).prob (fun y => Disjoint U (pins y)) ≤
      exp (-(m:ℝ)*(U.card/vol X)) := by
  have a (y : Fin m → X) : Disjoint U (pins y) ↔ sampleSet y ⊆ Uᶜ := by
    rw [disjoint_comm,disjoint_left]
    simp only [subset_iff,mem_compl,pins,sampleSet]
  simp_rw [a]
  change (samples X m).prob _ ≤ _
  rw [sample_prob,neg_mul,← mul_neg,exp_nat_mul]
  apply pow_le_pow_left₀ (div_nonneg (by positivity) (vol_pos _).le)
  have u := vol_pos X
  have v : ((Uᶜ.card:ℕ):ℝ) = vol X - U.card := by
    rw [card_compl,Nat.cast_sub (card_le_univ _),vol]
  rw [v,sub_div,div_self u.ne']
  linarith only [add_one_le_exp (-(U.card/vol X))]

theorem batch_dense (m : ℕ) (τ : Equiv.Perm X) (k : ℕ) :
    (batch (Fin m) X).prob (fun y => ¬ Fine.dense τ (pins y) k) ≤
      vol X * exp (-(m:ℝ)*(k/vol X)) := by
  let B := fun x y => Long τ x k ∧ Disjoint (Contact.path τ x k) (pins (I := Fin m) y)
  have h (x) : (batch (Fin m) X).prob (B x) ≤ exp (-(m:ℝ)*(k/vol X)) := by
    by_cases g : Long τ x k
    · simpa only [B,g,true_and,path_card g] using batch_void m (Contact.path τ x k)
    simp [Law.prob,B,g,(exp_pos _).le]
  refine ((batch (Fin m) X).prob_le_sum univ B ?_).trans
    ((sum_le_sum (fun x _ => h x)).trans_eq ?_)
  · intro y d
    by_contra v
    exact d fun x l w => v ⟨x,mem_univ _,l,w⟩
  rw [sum_const,nsmul_eq_mul,card_univ]
  rfl

omit [DecidableEq I] in
theorem dense_entries {x : I → Point 3 n} (a : Fine.dense (physical s n ω) (pins x) M)
    (i : I) : entries s n ω x i ^ 2 ≤ shortCrest s n M ω := by
  let j := (order (physical s n ω) x).symm i
  have l := a.small _ (pinned x j)
  rw [Parts.card _ (pinned x j)] at l
  have h := initial_long («π» := physical s n ω) (pinned x j)
  have b := (actual_time s n ω (x j) (lag (physical s n ω) (pins x) (x j)+1)).mp
    (by simpa using h)
  have z := le_shortMax s n M 0 ω (x j).property (le_min l b)
  rw [entries,receipt,outgoing,reward,actual_paid,div_pow,sq_sqrt (V_pos n).le,shortCrest]
  exact div_le_div_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) z 2) (V_pos n).le


theorem dense_rate {Q : ℝ} (a : 0 < Q) (b : 0 < M) (u : V n / Q < M + 1)
    (e : 12 * logSide n * Q ≤ m) :
    V n * exp (-(m:ℝ)*((M:ℝ)/V n)) ≤ 1 / V n := by
  have p := V_pos n
  have h := logSide_nn n
  have t : V n ≤ 2*(M:ℝ)*Q := by
    refine ((div_lt_iff₀ a).mp u).le.trans (mul_le_mul_of_nonneg_right ?_ a.le)
    have g : 1 ≤ (M:ℝ) := by exact_mod_cast b
    linarith
  have r : -(m:ℝ)*((M:ℝ)/V n) ≤ -((6:ℕ):ℝ)*logSide n := by
    rw [← mul_div_assoc,div_le_iff₀ p]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left t h,
      mul_le_mul_of_nonneg_right e (Nat.cast_nonneg M)]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr r) p.le).trans_eq ?_
  rw [neg_mul,exp_neg,exp_nat_mul,logSide,exp_log (sideR_pos n),vol_cube]
  have := sideR_pos n
  field_simp


theorem choose_crest :
    ∀ᶠ s : ℝ in atTop, ∀ u, Polylog u →
      ∃ (Q : ℕ → ℝ) (M : ℕ → ℕ), Polylog Q ∧
        (∀ᶠ n in atTop, 0 < Q n ∧ 0 < M n ∧ V n / Q n < M n + 1) ∧
        Tendsto (fun n => u n * ∫ ω, shortCrest s n (M n) ω ∂law 3 s) atTop (𝓝 0) := by
  filter_upwards [short_crest_log] with s h
  rintro u ⟨j,z⟩
  obtain ⟨ℓ,y⟩ := h 0 j
  let Q (n) := logSide n^ℓ
  let M (n) := ⌊V n / Q n⌋₊
  have b : Polylog Q := slow_log.pow ℓ
  have d : ∀ᶠ n in atTop, 0 < Q n :=
    (logSide_top.eventually (eventually_gt_atTop 0)).mono fun n e => pow_pos e _
  have c := volume_small.prod b
  refine ⟨Q,M,b,?_,?_⟩
  · filter_upwards [d,c.limit.eventually (ge_mem_nhds zero_lt_one)] with n a e
    refine ⟨a,Nat.le_floor ?_,Nat.lt_floor_add_one _⟩
    rw [← mul_div_assoc,mul_one,div_le_one (V_pos n)] at e
    simpa using (le_div_iff₀ a).mpr (show 1 * Q n ≤ V n by simpa using e)
  have l := y M (d.mono fun n e => (le_div_iff₀ e).mp
    (Nat.floor_le (div_nonneg (V_pos n).le e.le)))
  simp only [zero_add,pow_one] at l
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [z] with n hn
  have a : 0 ≤ ∫ ω, shortCrest s n (M n) ω ∂law 3 s := integral_nonneg (fun _ => (short_bounds ..).1)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg a]
  exact mul_le_mul_of_nonneg_right hn.2 a

end Marks

end PD3
