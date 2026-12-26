module

public import PD3.GridRemainder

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

def cutAt (n : ℕ) (x : ℝ) := 1 + |logSide n * x|

theorem cutAt_pos (n : ℕ) (x : ℝ) : 0 < cutAt n x := by unfold cutAt; positivity

theorem cutAt_price {x : ℝ} (b : 0 < logSide n) :
    |x| / cutAt n x ^ 2 ≤ 1 / logSide n := by
  have c := cutAt_pos n x
  rw [div_le_div_iff₀ (by positivity) b,one_mul,mul_comm,← abs_of_pos b,
    ← abs_mul]
  unfold cutAt
  nlinarith [abs_nonneg (logSide n*x),sq_nonneg |logSide n*x|]

def penaltyTerm (s : ℝ) (n m : ℕ) (u : ℝ) :=
  u * (4 * (m:ℝ)^2) * ∫ ω, crest s n ω^2 ∂law 3 s

def trim (s : ℝ) (n m : ℕ) (u : ℝ) := cutAt n (penaltyTerm s n m u)

theorem trim_small {m : ℕ → ℕ} {u : ℕ → ℝ}
    (y : Polylog (fun n => (m n:ℝ))) (w : Polylog u)
    (e : Polylog (fun n => ∫ ω, crest s n ω^2 ∂law 3 s)) :
    Polylog (fun n => trim s n (m n) (u n)) :=
  (slow_const 1).add (slow_log.mul ((w.mul ((slow_const 4).mul (y.pow 2))).mul e)).abs

theorem weighted_error (hs : 0 < s) (b : ∀ S k, |W S k| ≤ 1) (g : 0 < logSide n) (u : ℝ) :
    let C := trim s n (Fintype.card I) u
    |u * ∫ ω, orderGap s n r (gridPay W) ω ∂law 3 s| ≤
      |u| * |∫ ω, orderGap s n r (blockPay W C) ω ∂law 3 s| + 1 / logSide n := by
  intro C
  have p : 0 < C := cutAt_pos ..
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (gap_paid hs b p n r).2 (abs_nonneg u)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl (le_trans ?_ (cutAt_price (x := penaltyTerm s n (Fintype.card I) u) g))
  have z : 0 ≤ ∫ ω, crest s n ω^2 ∂law 3 s := integral_nonneg fun _ => sq_nonneg _
  unfold penaltyTerm
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*(Fintype.card I:ℝ)^2),
    abs_of_nonneg z]
  unfold C trim penaltyTerm
  exact le_of_eq (by ring)

def GridMix (s : ℝ) (R : ℕ → ℕ) :=
  ∀ (m : ℕ → ℕ) (u : ℕ → ℝ), Polylog (fun n => (m n:ℝ)) → Polylog u →
    ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = m n →
      ∀ W : Finset I → ℕ → ℝ, (∀ S k, |W S k| ≤ 1) →
        |u n * ∫ ω, orderGap s n (R n) (gridPay W) ω ∂law 3 s| ≤ z n

def Reorders (s : ℝ) (R : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ → ℕ) (l q : ℕ → ℝ), Polylog (fun n => (m n:ℝ)) → Polylog l → Polylog q →
      ∃ z : ℕ → ℝ, PowerDecay z ∧ ∀ᶠ n in atTop, 0 ≤ l n → 0 ≤ q n →
        ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = m n →
        ∀ f : Payoff I, BoundedTest f (l n) → Regular f (q n) →
          |∫ ω, orderGap s n (R n) f ω ∂law 3 s| ≤ z n

theorem grid_of_reorders :
    ∀ᶠ s : ℝ in atTop, ∀ R, Reorders s R → GridMix s R := by
  filter_upwards [crest_slow_all,eventually_gt_atTop 0] with s v hs
  intro R f m u y w
  let C (n) := trim s n (m n) (u n)
  have slow : Polylog C := trim_small y w (v 2)
  obtain ⟨z,t,e⟩ := f m _ _ y ((y.pow 2).mul (slow.pow 2))
    ((y.pow 2).mul ((slow_const 2).mul slow))
  have a := (t.prod w.abs).limit.add (logSide_top.const_div_atTop 1)
  rw [zero_add] at a
  refine ⟨_,a,?_⟩
  filter_upwards [e,logSide_top.eventually (eventually_gt_atTop 0)] with n c l
  intro I _ _ i W h
  have q : 0 < C n := cutAt_pos ..
  refine (weighted_error hs h l (u n)).trans ?_
  rw [i]
  refine add_le_add (mul_le_mul_of_nonneg_left (c (by positivity) (by positivity)
    I i (blockPay W (C n)) ?_ ?_) (abs_nonneg _)) le_rfl
  · rw [← i]; exact bounded_block h q.le
  rw [← i]; exact regular_block h q.le

theorem grid_reorders :
    ∀ᶠ s : ℝ in atTop, ∃ (R : ℕ → ℕ) (k : ℕ), 0 < k ∧
      (∀ᶠ n in atTop, side n ^ 2 ≤ R n ∧ (2*R n)^k * side n ≤ volumeN n^k) ∧
      Reorders s R ∧ GridMix s R := by
  filter_upwards [physical_shuffle,grid_of_reorders] with s h a
  obtain ⟨R,k,p,b,f⟩ := h
  exact ⟨R,k,p,b,f,a R f⟩

theorem grid_mix :
    ∀ᶠ s : ℝ in atTop, ∃ (R : ℕ → ℕ) (k : ℕ), 0 < k ∧
      (∀ᶠ n in atTop, side n ^ 2 ≤ R n ∧ (2*R n)^k * side n ≤ volumeN n^k) ∧
      GridMix s R := by
  filter_upwards [grid_reorders] with s h
  obtain ⟨R,k,p,b,_,a⟩ := h
  exact ⟨R,k,p,b,a⟩

end Marks

end PD3
