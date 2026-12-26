module

public import PD3.SurveyFamily

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Survey
open Current Current.Damped Probe
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Survey I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}

variable {ι : Type} [Fintype ι] (f : I → ℝ) (Z : ι → X → ℝ)

def freeCost (g : X → ℝ) :=
  ∑ i, (D.p i).mass true / (D.p i).mass false *
    (GateCharge.off D.hiddenBits (D.weightedField f g) i)^2

namespace Window
variable {D} (v : D.Window G l h K low)
include v

theorem free_unit (b : ∀ i, |f i| ≤ 1) (g : X → ℝ) :
    D.freeCost f g ≤ ∑ i ∈ univ.filter (fun i => h i = true), g (D.C.edge i).x ^ 2 := by
  rw [freeCost,sum_filter]
  apply sum_le_sum
  intro i _
  by_cases e : h i = true
  · rw [ite_eq_left e]
    refine (mul_le_of_le_one_left (sq_nonneg _)
      ((div_le_one (v.toWindow.inactive i).1).mpr (v.toWindow.inactive i).2)).trans ?_
    unfold GateCharge.off
    split
    · simpa using sq_nonneg (g (D.C.edge i).x)
    rw [weightedField,mul_pow]
    apply mul_le_of_le_one_left (sq_nonneg _)
    simpa using pow_le_pow_left₀ (abs_nonneg _) (b i) 2
  simp [v.rates,Flags.rates,e,Law.coin]

theorem family_free (b : ∀ i, |f i| ≤ 1) (q : ∀ x, ∑ i, Z i x ^ 2 ≤ 1) :
    ∑ i, D.freeCost f (Z i) ≤ K * vol X := by
  refine (sum_le_sum (s := univ) fun i _ => v.free_unit f b (Z i)).trans ?_
  rw [sum_comm]
  exact (sum_le_card_nsmul _ _ _ (fun i _ => q (D.C.edge i).x)).trans
    (by rw [nsmul_eq_mul,mul_one]; exact v.toWindow.candidates)

theorem family_source (b : ∀ i, |f i| ≤ 1) (q : ∀ x, ∑ i, Z i x ^ 2 ≤ 1) :
    ∑ i, ∑ z, D.source f (Z i) z ^ 2 ≤ K * vol X := by
  refine le_trans ?_ ((D.source_square f Z b q (D.slit h univ)).trans v.toWindow.slit_volume)
  exact le_of_eq (sum_congr rfl fun i _ => (sum_subset (subset_univ _) fun z _ w => by
    rw [v.vanishing_source f _ w]; norm_num).symm)

theorem test_energy (g : X → ℝ) :
    D.testCost f g ≤ 4 * D.freeCost f g + 4 * (∑ z, D.source f g z ^ 2) +
      4 * D.bareWork (D.response f g) := by
  have t := GateCharge.residual_energy D.C₀ D.p (P := D.P) (U := D.hiddenRows) (v := D.w)
    (D.frozen_grounded v.active) (fun i => (v.toWindow.inactive i).1) (D.weightedField f g) 0
  simpa only [Pi.zero_apply,add_zero] using! t

theorem family_energy (b : ∀ i, |f i| ≤ 1) (q : ∀ x, ∑ i, Z i x ^ 2 ≤ 1) :
    ∑ i, D.testCost f (Z i) ≤ 8*K*vol X + 4*D.familyWork f Z := by
  refine (sum_le_sum (s := univ) fun i _ => v.test_energy f (Z i)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  unfold familyWork
  linarith only [v.family_free f Z b q,v.family_source f Z b q]

end Window

end Survey
end Gap

end PD3
