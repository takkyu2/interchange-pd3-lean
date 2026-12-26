module

public import PD3.OrderScale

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

def actual (s : ℝ) (n : ℕ) (ω : Ω) (x _ : Point 3 n) :=
  (lift s n ω x.val 0:ℝ) / √(V n)

def orderGap (s : ℝ) (n r : ℕ) (f : Payoff I) (ω : Ω) :=
  delta (physical s n ω) r (actual s n ω) f

theorem delta_price {f : Payoff I} (h : BoundedTest f L)
    (σ : State n) (r : ℕ) (g : Point 3 n → Point 3 n → ℝ) : |delta σ r g f| ≤ 2*L := by
  refine (abs_mean _ ?_).trans_eq (Law.const ..)
  intro x
  exact (abs_sub ..).trans ((add_le_add
    ((abs_mean _ fun ρ => h ..).trans_eq (Law.const ..)) (h ..)).trans_eq (two_mul L).symm)

theorem orderGap_int {f : Payoff I} (h : BoundedTest f L) (s : ℝ) (n r : ℕ) :
    Integrable (orderGap s n r f) (law 3 s) := by
  have a : Measurable (orderGap s n r f) := measurable_obs s n fun _ ρ g =>
    delta (restrictBox n ρ) r (fun x _ => (g x.val 0:ℝ) / √(V n)) f
  exact (integrable_const (2*L)).mono' a.aestronglyMeasurable (ae_of_all _ fun ω =>
    by rw [Real.norm_eq_abs]; exact delta_price h ..)

theorem orderGap_eq (f : Payoff I) (r : ℕ) (z : peak s n 0 ω ≤ rangeStep n) :
    orderGap s n r f ω = delta (physical s n ω) r (value n) f := by
  have eq : flow (physical s n ω) (actual s n ω) = flow (physical s n ω) (value n) := by
    ext x
    rw [flow,flow,actual,value,decoded (step_short n) z,oneMove]
    field_simp [(step_pos n).ne']
  have u (x : I → Point 3 n) : assess x r f (mass n) (actual s n ω) (physical s n ω) =
      assess x r f (mass n) (value n) (physical s n ω) := by
    ext ρ
    unfold assess receipt outgoing
    rw [eq]
  simp only [orderGap,delta,u]

theorem orderGap_compare (hL : 0 ≤ L) {f : Payoff I} (b : BoundedTest f L)
    (s : ℝ) (r : ℕ) (v : logSide n ^ 2 ≤ rangeStep n) :
    |(∫ ω, orderGap s n r f ω ∂law 3 s) -
      (spatialLaw s n).E (fun σ => delta σ r (value n) f)| ≤
        4*L * ∫ ω, largeLeg s n ω ∂law 3 s := by
  have i := orderGap_int b s n r
  have j := state_integrable s n (fun σ => delta σ r (value n) f)
  rw [spatial_E,← integral_sub i j,← integral_const_mul]
  refine (abs_integral_le_integral_abs ..).trans
    (integral_mono (i.sub j).abs ((large_int s n).const_mul _) ?_)
  intro ω
  dsimp only
  rcases le_or_gt (peak s n 0 ω) (logSide n^2) with t|t
  · rw [orderGap_eq _ _ (t.trans v),sub_self,abs_zero]
    exact mul_nonneg (by positivity) (large_nn ..)
  rw [largeLeg,ind_true t,mul_one]
  exact (abs_sub ..).trans ((add_le_add (delta_price b ..) (delta_price b ..)).trans_eq (by ring))

/-- With replacement and the original rate-one clock history. The same
cutoff works for every polylogarithmic number of marks, test bound and
Lipschitz constant. The two arrays supplied to a test are incoming length
divided by V and incoming lifted displacement divided by sqrt V. -/
theorem physical_shuffle :
    ∀ᶠ s : ℝ in atTop, ∃ (R : ℕ → ℕ) (k : ℕ), 0 < k ∧
      (∀ᶠ n in atTop, side n ^ 2 ≤ R n ∧ (2*R n)^k * side n ≤ volumeN n^k) ∧
      ∀ (m : ℕ → ℕ) (l q : ℕ → ℝ), Polylog (fun n => (m n:ℝ)) → Polylog l → Polylog q →
      ∃ z : ℕ → ℝ, PowerDecay z ∧ ∀ᶠ n in atTop, 0 ≤ l n → 0 ≤ q n →
        ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = m n →
        ∀ f : Payoff I, BoundedTest f (l n) → Regular f (q n) →
          |∫ ω, orderGap s n (R n) f ω ∂law 3 s| ≤ z n := by
  filter_upwards [setup_order,eventually_gt_atTop 0] with s h hs
  obtain ⟨R,E,k,p,a,b,c,d,t⟩ := h
  refine ⟨R,k,p,t.mono (fun _ u => ⟨u.1,u.2.1⟩),?_⟩
  intro m l q v y w
  have e := bill_small a b c d v y w
  refine ⟨_,(((rare_leg hs).power.prod ((slow_const 4).mul y)).add e),?_⟩
  filter_upwards [t,readable] with n g u
  intro h₁ h₂ I _ _ i f j o
  have z := order_delta g.2.2 h₁ h₂ j o
  rw [i] at z
  have d := orderGap_compare h₁ j s (R n) u
  have y (a b : ℝ) : |a| ≤ |a-b| + |b| := by simpa using abs_sub_le a b 0
  exact (y ..).trans (add_le_add d z)

end Marks

end PD3
