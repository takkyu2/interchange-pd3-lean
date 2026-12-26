module

public import PD3.SurveyZone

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

open Probe.Layout
variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}
variable {t d : ℕ} {W : Finset X}
variable {Y : Finset (I × X)} {f : I → ℝ}
variable {ι : Type} [Fintype ι] {Z : ι → X → ℝ}

def openPrice (B j R r t : ℕ) (K low A : ℝ) (b : ℕ) :=
  shiftPrice B j R r K low A + (b:ℝ)*size (4*r)*(2*squareLoss B j R r t K low)

def rowError (D : Survey I X) (G : Ground X) (B j R r t : ℕ) (l : List I)
    (s : X → X) (f : I → ℝ) (Z : ι → X → ℝ) (K low : ℝ) (x : X) :=
  rowLoss D G B j R r l s f Z x +
    if x ∈ zone D G r then 2*squareLoss B j R r t K low * D.familyWork f Z else 0

include v

theorem rowError_ge (B j R r t : ℕ) (s : X → X) (f : I → ℝ) (Z : ι → X → ℝ) (x : X) :
    rowLoss D G B j R r l s f Z x ≤ rowError D G B j R r t l s f Z K low x := by
  have := D.family_nonneg f Z
  have := (bundle_nonneg B j R r t v.bound v.positive).1
  apply le_add_of_nonneg_right
  split <;> positivity

include a

theorem rowError_total {A : ℝ} {b : ℕ} (cap : D.chosen.card ≤ b) (t : ℕ)
    (m : G.energy ∅ (D.coupling f Z s) ≤ A * D.familyWork f Z) :
    ∑ x, rowError D G B j R r t l s f Z K low x ≤
      openPrice B j R r t K low A b * D.familyWork f Z := by
  have := D.family_nonneg f Z
  have := (bundle_nonneg B j R r t v.bound v.positive).1
  have c := (zone_card C D r).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (by unfold size; positivity))
  unfold rowError openPrice
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,add_mul]
  exact add_le_add (a.rowLoss_total v m) ((mul_le_mul_of_nonneg_right c
    (by positivity)).trans_eq (mul_assoc ..).symm)

theorem terminal_square (g : ∀ x, ∑ i, Z i x ^ 2 ≤ 1) (f : I → ℝ)
    (top : Moving.Top N t) (line : D.Usable G N r d) (e : EndsHere D G r z) :
    (assembled D f Z z - D.coupling f Z s (D.C.edge z.1).x)^2 ≤
      rowError D G B j R r t l s f Z K low z.2 := by
  rw [rowError,ite_eq_left (near_zone C e),rowLoss]
  have u := assembled_terminal v g B j R f e
  have w := a.coupling_square v g f top line (D.C.edge z.1).x
  linarith only [u,w,shiftCost_nn D s f Z G z.2,
    district_nn G B j R r (D.coupling f Z s) z.2,
    sq_nonneg (assembled D f Z z + D.coupling f Z s (D.C.edge z.1).x)]

end Layout

end Survey
end Gap

end PD3
