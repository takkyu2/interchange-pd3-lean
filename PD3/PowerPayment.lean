module

public import PD3.PowerVisible

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {ι : Type} [Fintype ι] (c : Wiring S G) (P : Finset S)
  (ρ : ι → ℝ) (g : ι → S → S → ℝ) (w : G → Bool)
variable (p : G → Law Bool) (good : (G → Bool) → Prop) (e : ℕ)

def payment (f : S → S → ℝ) :=
  kept c p P good f w + dropped c p P good f w

theorem payment_le (f : S → S → ℝ) :
    lost c p P good f w ^ 2 + refFlow c p P (selected c p P good) f w ^ 2 +
      selected c p P good (dead (c.perm w) P) w * refEnergy c p P f w ≤
    payment c P w p good f := by
  have a : 0 ≤ arcSum (c.perm w) P f := sum_nonneg fun _ _ => sq_nonneg _
  have r : 0 ≤ refEnergy c p P f w :=
    sum_nonneg fun _ _ => (joint p).nonneg_E fun _ => sq_nonneg _
  unfold payment kept dropped refFlow rateCost
  by_cases j : Accept c p P good (dead (c.perm w) P) w
  · simp only [selected,ind_true j,one_mul,sub_self,zero_mul,add_zero]
    linarith only [r,sq_nonneg (lost c p P good f w),
      sq_nonneg (residualTrace c p P f (dead (c.perm w) P) w)]
  simp only [selected,ind_false j,zero_mul,sub_zero,one_mul,zero_add]
  linarith only [a,sq_nonneg (lost c p P good f w)]

theorem total_payment (q : ∀ i, 0 ≤ ρ i) :
    traceError c P ρ g w p good + refSize c P ρ g w p good ≤
    ∑ i, ρ i * payment c P w p good (g i) := by
  unfold traceError traceSize omitted refSize quad
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (payment_le c P w p good (g i)) (q i)

theorem demand_cap {L M : ℝ} (n : ℕ) (q : ∀ i, 0 ≤ ρ i) (hp : 0 ≤ L)
    (a : ∀ A ⊆ P, A.card ≤ e → conditional c P ρ g w p A ≤ M)
    (b : tolerance e n * ((∑ i, ρ i * payment c P w p good (g i)) + M) ≤
      L + total c P ρ g w) :
    demand c P ρ g w p good e n ≤ L := by
  refine max_le hp (sub_le_iff_le_add.mpr ?_)
  exact (mul_le_mul_of_nonneg_left (add_le_add (total_payment c P ρ g w p good q)
    (ceiling_le c P ρ g w p e a)) (zero_le_one.trans (tolerance_one e n))).trans b

end Current.Moment

end PD3
