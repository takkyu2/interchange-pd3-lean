module

public import PD3.MomentCount
public import PD3.BlockMass

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

open Nat (factorial)
namespace Ewens

variable {I J : Type} [DecidableEq I] {d : I → ℕ} {A S : Finset I}

open Marks

variable [Fintype I]

theorem all_draws (d : I → ℕ) :
    choices (proj d) univ = orders (together d) := by
  ext σ
  rw [choices_mem,orders,mem_filter,and_iff_right (mem_univ _)]
  simp only [Fits,Inside,pile_mem,mem_univ,true_implies,not_true_eq_false,false_implies,
    implies_true,true_and,accepts,together,Together,proj]

omit [DecidableEq I] in
theorem scale_power (θ : ℝ) (u : Sticks) (k : ℕ) (l : 0 < k) :
    (∑' j, (θ * pd u j)^k) = θ^k * powerMass k u := by
  simp_rw [mul_pow,tsum_mul_left,(pd_power u l).tsum_eq]

theorem ranked_moment (θ : ℝ) (v : ∀ i, 0 < d i) :
    (∫ u, mixed d (fun j => θ * pd u j) ∂sticks) =
      θ ^ Fintype.card (Draw d) *
        ((orders (together d)).card / (Nat.factorial (Fintype.card (Draw d)):ℝ)) := by
  unfold mixed
  simp_rw [fun u i => scale_power θ u (d i) (v i),prod_mul_distrib,
    prod_pow_eq_pow_sum,integral_const_mul,product_integral v,all_draws]
  rw [← order_univ]
  rfl

/-- The physical and stick-breaking models agree on the full algebra of
mixed power sums of degrees at least two. -/
theorem matching :
    ∀ᶠ s : ℝ in atTop, ∀ (I : Type) [Fintype I] [DecidableEq I] (d : I → ℕ),
      (∀ i, 2 ≤ d i) →
      Tendsto (fun n => ∫ ω, mixed d (share s n ω) ∂Toth34.law 3 s) atTop
        (𝓝 (∫ u, mixed d (fun j => Toth34.theta 3 s * pd u j) ∂sticks)) := by
  filter_upwards [mixed_limit] with s h
  intro I _ _ d v
  rw [ranked_moment _ (fun i => (by decide : 0 < 2).trans_le (v i))]
  exact h I d v

end Ewens

end PD3
