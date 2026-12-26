module

public import PD3.SurveyField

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

def familyWork := ∑ i, D.bareWork (D.response f (Z i))
def coupling (s : X → X) (x : X) :=
  ∑ i, Z i x * D.potentialAt (D.response f (Z i)) (s x)

def errorTerm (s : X → X) (P : Finset (I × X)) :=
  ∑ i, ∑ z ∈ P, D.source f (Z i) z * D.offset s (D.response f (Z i)) z

theorem family_nonneg : 0 ≤ D.familyWork f Z :=
  sum_nonneg fun _ _ => D.bare_nonneg _

theorem source_square (b : ∀ i, |f i| ≤ 1)
    (q : ∀ x, ∑ i, Z i x ^ 2 ≤ 1) (P : Finset (I × X)) :
    ∑ i, ∑ z ∈ P, D.source f (Z i) z ^ 2 ≤ P.card := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ 1 ?_).trans_eq (by rw [nsmul_eq_mul,mul_one])
  exact fun z _ => (sum_le_sum fun i _ => D.source_le f (Z i) b z).trans (q _)

namespace Window
variable {D} (v : D.Window G l h K low)
include v

theorem vanishing_source (f : I → ℝ) (g : X → ℝ) {z : I × X}
    (a : z ∉ D.slit h univ) : D.source f g z = 0 := by
  obtain ⟨i,x⟩ := z
  exact v.forced_skip _ i x fun e => a ((D.in_slit ..).mpr ⟨mem_univ _,e⟩)

end Window

end Survey
end Gap

end PD3
