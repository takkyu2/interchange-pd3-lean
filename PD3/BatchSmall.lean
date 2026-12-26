module

public import PD3.FiniteWindow
public import PD3.WideBatch
public import PD3.EntryMean

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s : ℝ} {n r m k M : ℕ} {R : ℕ → ℕ} {u : ℕ → ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {ω : Ω}

/-- The sample size is ⌈(log L)^q⌉. Each target accuracy is valid for
every sufficiently large fixed q, before sending the volume to infinity. -/
def BatchSmall (f : ℕ → ℕ → ℝ) :=
  ∀ u, Polylog u → ∀ᶠ q : ℕ in atTop, Tendsto (fun n => u n * f q n) atTop (𝓝 0)

namespace BatchSmall
variable {f g : ℕ → ℕ → ℝ}

theorem limit (b : BatchSmall f) :
    ∀ᶠ q in atTop, Tendsto (f q) atTop (𝓝 0) := by
  simpa only [one_mul] using b _ (slow_const 1)

theorem embed (a : ∀ q, LogNegligible (f q)) : BatchSmall f :=
  fun u p => Eventually.of_forall (fun q => a q u p)

theorem add (a : BatchSmall f) (b : BatchSmall g) :
    BatchSmall (fun q n => f q n + g q n) := by
  intro u p
  filter_upwards [a u p,b u p] with q x y
  simpa only [mul_add,zero_add] using x.add y

theorem sub (a : BatchSmall f) (b : BatchSmall g) :
    BatchSmall (fun q n => f q n - g q n) := by
  intro u p
  filter_upwards [a u p,b u p] with q x y
  simpa only [mul_sub,sub_zero] using x.sub y

theorem mul (a : BatchSmall f) (b : Polylog u) :
    BatchSmall (fun q n => u n * f q n) := by
  intro v p
  simpa only [mul_assoc] using a _ (p.mul b)

theorem mono (a : BatchSmall f)
    (b : ∀ᶠ q in atTop, ∀ᶠ n in atTop, |g q n| ≤ f q n) :
    BatchSmall g := by
  intro v p
  filter_upwards [a _ p.abs,b] with q h t
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [t] with n e
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left e (abs_nonneg _)

theorem congr (a : BatchSmall f) (b : ∀ q n, f q n = g q n) : BatchSmall g :=
  (show f = g from funext fun q => funext (b q)) ▸ a

theorem of_nn (b : ∀ q n, 0 ≤ f q n)
    (a : ∀ u, Polylog u → (∀ n, 0 ≤ u n) →
      ∀ᶠ q : ℕ in atTop, ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, u n * f q n ≤ v n) :
    BatchSmall f := by
  intro u p
  filter_upwards [a _ p.abs (fun _ => abs_nonneg _)] with q s
  obtain ⟨v,h,l⟩ := s
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (b q _)] using l

end BatchSmall

theorem unseen_small :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R →
      BatchSmall (fun q n => unseen s n (R n) (logRank q n)) := by
  obtain ⟨s₀,_,t⟩ := three_dimensions
  filter_upwards [choose_short,debit_wide,mass_limit,eventually_ge_atTop s₀,
    eventually_gt_atTop 0] with s c d v hs' hs
  obtain ⟨η,p,y⟩ := exists_between (t s hs').2.2.1
  unfold MassLimit at v
  have cut : ∀ᶠ n in atTop, η ≤ Nm s n / V n := v.eventually (le_mem_nhds y)
  intro k R z
  refine BatchSmall.of_nn (fun _ _ => unseen_nn hs _ _ _) ?_
  intro u up un
  obtain ⟨Q,M,r,good,l⟩ := c _ up k R z
  filter_upwards [d k R z _ (up.mul (rate_slow r (slow_const 6) η))] with q j
  have cmp := l.add j
  rw [add_zero] at cmp
  refine ⟨_,cmp,?_⟩
  filter_upwards [good,cut,logRank_pos q] with n G e a
  have B := mul_le_mul_of_nonneg_left (unseen_mean hs p e G.1 G.2.1 G.2.2 a) (un n)
  simpa only [mul_add,mul_assoc,unseen] using B

end Marks

end PD3
