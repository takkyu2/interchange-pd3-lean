module

public import PD3.SlitSums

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


def exposedPorts (h : I → Bool) := D.slit h univ \ D.unmarked

def innerPorts (G : Ground X) (r : ℕ) (h : I → Bool) :=
  (D.exposedPorts h).filter fun z => z.2 ∈ D.regionP G r

def outerPorts (G : Ground X) (r : ℕ) (h : I → Bool) :=
  D.exposedPorts h \ D.innerPorts G r h

theorem inner_subset : D.innerPorts G r h ⊆ D.exposedPorts h := filter_subset ..

theorem outer_subset : D.outerPorts G r h ⊆ D.slit h univ :=
  Subset.trans sdiff_subset sdiff_subset

namespace Window
variable {D} (v : D.Window G l h K low)
include v

theorem inner_bound (C : Chart 3 N G) (r : ℕ) :
    ((D.innerPorts G r h).card:ℝ) ≤ D.P.card * (size (2*r) * K) := by
  have k : D.innerPorts G r h ⊆ D.slit h (D.regionP G r) := by
    intro z hz
    obtain ⟨p,e⟩ := mem_filter.mp hz
    exact (D.in_slit ..).mpr ⟨e,((D.in_slit ..).mp (mem_sdiff.mp p).1).2⟩
  refine (Nat.cast_le.mpr (card_le_card k)).trans ((v.slit_card _).trans ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ v.bound
  unfold size
  exact_mod_cast D.pin_count C r

theorem restrict_source (f : I → ℝ) (g : X → ℝ) (H : I × X → ℝ) :
    (∑ z, D.source f g z * H z) =
      ∑ z ∈ D.exposedPorts h, D.source f g z * H z := by
  refine (sum_subset (subset_univ _) fun z _ b => ?_).symm
  by_cases d : z ∈ D.unmarked
  · rw [D.source_zero f g d,zero_mul]
  rw [v.vanishing_source f g (fun a => b (mem_sdiff.mpr ⟨a,d⟩)),zero_mul]

theorem port_split (f : I → ℝ) (g : X → ℝ) (s : X → X) (r : ℕ) :
    let u := D.response f g
    D.bareWork u = 2 * ((∑ z ∈ D.outerPorts G r h, D.source f g z * D.offset s u z) +
      (∑ z ∈ D.innerPorts G r h, D.source f g z * D.offset s u z) -
      ∑ x, D.current f x * (g x * D.potentialAt u (s x))) := by
  dsimp only
  rw [D.response_work f g v.active s,v.restrict_source,outerPorts,
    sum_sdiff (D.inner_subset (G := G) (r := r) (h := h))]
end Window

end Probe
end Gap

end PD3
