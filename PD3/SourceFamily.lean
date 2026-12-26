module

public import PD3.PortError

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

theorem family_error (b : ∀ i, |f i| ≤ 1) (q : ∀ x, ∑ i, Z i x ^ 2 ≤ 1)
    {P : Finset (I × X)} {M : ℝ} (s : X → X)
    (n : ∀ i, ∑ z ∈ P, D.offset s (D.response f (Z i)) z ^ 2 ≤
      M * D.bareWork (D.response f (Z i))) :
    D.errorTerm f Z s P ^ 2 ≤ P.card * (M * D.familyWork f Z) := by
  have k := sum_mul_sq_le_sq_mul_sq ((univ : Finset ι) ×ˢ P)
    (fun t => D.source f (Z t.1) t.2)
    (fun t => D.offset s (D.response f (Z t.1)) t.2)
  simp only [sum_product] at k
  have g := sum_le_sum (s := univ) (fun i _ => n i)
  rw [← mul_sum] at g
  exact k.trans (mul_le_mul (D.source_square f Z b q P) g
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

namespace Window
variable {D} (v : D.Window G l h K low)
include v

theorem family_split (s : X → X) (r : ℕ) :
    D.familyWork f Z = 2 * (D.errorTerm f Z s (D.outerPorts G r h) +
      D.errorTerm f Z s (D.innerPorts G r h) - ∑ x, D.current f x * D.coupling f Z s x) := by
  unfold familyWork
  simp only [v.port_split f _ s r,← mul_sum,sum_sub_distrib,sum_add_distrib]
  unfold errorTerm coupling
  congr 2
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum ..).symm

end Window

end Probe
end Gap

end PD3
