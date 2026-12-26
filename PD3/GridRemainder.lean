module

public import PD3.BoundedMoment

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Gap Gap.Wind Pin TraceArc MarkedCurrent PD3.Dyadic Real
set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {s ε L H : ℝ} {n r : ℕ} {ω : Ω} {σ : State n}
variable {C : ℝ} {W : Finset I → ℕ → ℝ}

theorem actual_paid (s : ℝ) (n : ℕ) (ω : Ω) (x : Point 3 n) (t : ℕ) :
    paid (physical s n ω) (flow (physical s n ω) (actual s n ω)) x t =
      (PD3.S s n ω x.val t 0:ℝ) / √(V n) := by
  simp only [paid,flow,actual,iterate_physical,← sum_div,← Int.cast_sum,PD3.S]
  rw [Finset.sum_apply 0]

def entries (s : ℝ) (n : ℕ) (ω : Ω) (x : I → Point 3 n) :=
  receipt (physical s n ω) x (actual s n ω)

omit [DecidableEq I] in
theorem entries_sq (s : ℝ) (n : ℕ) (ω : Ω) (x : I → Point 3 n) (i : I) :
    entries s n ω x i ^ 2 ≤ crest s n ω := by
  let j := (order (physical s n ω) x).symm i
  have a := initial_long («π» := physical s n ω) (pinned x j)
  have b := (actual_time s n ω (x j) (lag (physical s n ω) (pins x) (x j)+1)).mp
    (by simpa using a)
  have z := le_maximum s n 0 ω (x j).property b
  rw [entries,receipt,outgoing,reward,actual_paid,div_pow,sq_sqrt (V_pos n).le,crest]
  exact div_le_div_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) z 2) (V_pos n).le

def observedGap (s : ℝ) (n r : ℕ) (W : Finset I → ℕ → ℝ) (ω : Ω) (x : I → Point 3 n) :=
  let σ := physical s n ω
  let S := roster σ x r
  let v := entries s n ω x
  (shuffle S).E (fun ρ => moment S (W S) ρ v) - moment S (W S) (order σ x) v

theorem gap_formula (W : Finset I → ℕ → ℝ) (s : ℝ) (n r : ℕ) (ω : Ω) :
    orderGap s n r (gridPay W) ω = (batch I (Point 3 n)).E (observedGap s n r W ω) := rfl

theorem gap_error (b : ∀ S k, |W S k| ≤ 1) (p : 0 < C) (s : ℝ) (n r : ℕ) (ω : Ω) :
    |orderGap s n r (gridPay W) ω - orderGap s n r (blockPay W C) ω| ≤
      (4*(Fintype.card I:ℝ)^2/C^2)*crest s n ω^2 := by
  let σ := physical s n ω
  let f (x : I → Point 3 n) := assess x r (gridPay W) (mass n) (actual s n ω) σ
  let g (x : I → Point 3 n) := assess x r (blockPay W C) (mass n) (actual s n ω) σ
  have h (x) (ρ) : |f x ρ - g x ρ| ≤ (2*(Fintype.card I:ℝ)^2/C^2)*crest s n ω^2 :=
    remove_block b p (crest_nn ..) (entries_sq s n ω x) _ _ _
  rw [orderGap,orderGap,delta,delta,← Law.sub]
  refine (abs_mean _ ?_).trans_eq (Law.const ..)
  intro x
  let ν := shuffle (roster σ x r)
  change |ν.E (f x) - f x (order σ x) - (ν.E (g x) - g x (order σ x))| ≤ _
  rw [sub_sub_sub_comm,← ν.sub]
  exact (abs_sub ..).trans ((add_le_add ((abs_mean ν (h x)).trans_eq (Law.const ..))
    (h x _)).trans_eq (by ring))

theorem gap_paid (hs : 0 < s) (b : ∀ S k, |W S k| ≤ 1) (p : 0 < C) (n r : ℕ) :
    Integrable (orderGap s n r (gridPay W)) (law 3 s) ∧
    |∫ ω, orderGap s n r (gridPay W) ω ∂law 3 s| ≤
      |∫ ω, orderGap s n r (blockPay W C) ω ∂law 3 s| +
        (4*(Fintype.card I:ℝ)^2/C^2) * ∫ ω, crest s n ω^2 ∂law 3 s := by
  let f := orderGap s n r (gridPay W)
  let g := orderGap s n r (blockPay W C)
  have a (U : Payoff I) : Measurable (orderGap s n r U) := measurable_obs s n fun _ ρ z =>
    delta (restrictBox n ρ) r (fun x _ => (z x.val 0:ℝ) / √(V n)) U
  have u := orderGap_int (bounded_block b p.le) s n r
  have v := (crest_integrable hs n 2).const_mul (4*(Fintype.card I:ℝ)^2/C^2)
  have y : Integrable (fun ω => f ω - g ω) (law 3 s) :=
    v.mono' ((a _).sub (a _)).aestronglyMeasurable (ae_of_all _ fun ω =>
      by rw [Real.norm_eq_abs]; exact gap_error b p s n r ω)
  have t : Integrable f (law 3 s) := by
    have z : Integrable (fun ω => f ω - g ω + g ω) (law 3 s) := y.add u
    simpa using z
  refine ⟨t,?_⟩
  have j := (abs_integral_le_integral_abs (μ := law 3 s) (f := fun ω => f ω - g ω)).trans
    (integral_mono y.abs v (gap_error b p s n r))
  rw [integral_sub t u,integral_const_mul] at j
  simpa [f,g,add_comm] using (abs_sub_le (∫ ω, f ω ∂law 3 s) (∫ ω, g ω ∂law 3 s) 0).trans
    (add_le_add j le_rfl)

end Marks

end PD3
