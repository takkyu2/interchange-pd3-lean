module

public import PD3.MixedRows

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}

variable {t : ℕ}

variable {Y : Finset (I × X)} {f : I → ℝ}

variable {ι : Type} [Fintype ι] {Z : ι → X → ℝ}

def shiftCost (D : Probe I X) (s : X → X) (f : I → ℝ) (Z : ι → X → ℝ)
    (G : Ground X) (x : X) :=
  ∑ i, Grid.charge G ∅ (D.potentialAt (D.response f (Z i)) ∘ s) x 1

theorem shiftCost_nn (D : Probe I X) (s : X → X) (f : I → ℝ) (Z : ι → X → ℝ)
    (G : Ground X) (x : X) : 0 ≤ shiftCost D s f Z G x :=
  sum_nonneg fun _ _ => Grid.charge_nonneg ..

def rowLoss (D : Probe I X) (G : Ground X) (B j R r : ℕ) (l : List I)
    (s : X → X) (f : I → ℝ) (Z : ι → X → ℝ) (x : X) :=
  2 * responseLoss D G B j R r l f Z x + 2 * shiftCost D s f Z G x +
    2 * district G B j R r (D.coupling f Z s) x

theorem rowLoss_nn (D : Probe I X) (G : Ground X) (B j R r : ℕ) (l : List I)
    (s : X → X) (f : I → ℝ) (Z : ι → X → ℝ) (x : X) :
    0 ≤ rowLoss D G B j R r l s f Z x := by
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (responseLoss_nonneg ..))
    (mul_nonneg (by norm_num) (shiftCost_nn ..))) (mul_nonneg (by norm_num) (district_nn ..))

include a v

theorem shiftCost_total (f : I → ℝ) (Z : ι → X → ℝ) :
    ∑ x, shiftCost D s f Z G x ≤ 27 * spatialLoss B j R r K low * D.familyWork f Z := by
  unfold shiftCost familyWork
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  let u := D.response f (Z i)
  have h := Tent.local_total C (D.potentialAt u ∘ s) 1
  norm_num at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (a.grid u v (v.driven_idle _)) (by norm_num))

def shiftPrice (B j R r : ℕ) (K low A : ℝ) :=
  2 * siteCost B j R r K low + 54 * spatialLoss B j R r K low + 2 * localLoss B j (2*r) R * A

theorem rowLoss_total {A : ℝ}
    (m : G.energy ∅ (D.coupling f Z s) ≤ A * D.familyWork f Z) :
    ∑ x, rowLoss D G B j R r l s f Z x ≤ shiftPrice B j R r K low A * D.familyWork f Z := by
  have g := (district_total C B j R r _).trans (mul_le_mul_of_nonneg_left m
    (localLoss_nonneg ..))
  unfold rowLoss shiftPrice
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  linarith only [g,responseLoss_total v C B j R r f Z,a.shiftCost_total v f Z]

end Layout
end Probe
end Gap

end PD3
