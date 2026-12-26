module

public import PD3.LoopLift
public import PD3.WindingMesh
public import PD3.PhysicalGap
public import PD3.PhysicalBound

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (w : I → Bool)
  {U P : Finset X} {x : X}

namespace PeriodFlow

theorem spatial_scatter (P : Finset X) (g : I × X → I × X → ℝ) :
    scatter (turn C w) P (block C w (row C.circuit.wiring g w)) ≤
      measured C.circuit.wiring (pins C P) g w := by
  refine le_trans ?_ (scatter_measured ..)
  exact add_le_add (project_loops C w P _ _ (fun _ h => block_closed C w h _))
    (arc_project C w P g).symm.le

end PeriodFlow
end Current

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Wind
open Current Canopy Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  (S : Schedule I X) (p : I → Law Bool) {q low K s δ : ℝ}

open Probe Probe.Layout Real
variable {f : I → ℝ} {d t τ : ℕ} {l m : List I} (D : Probe I X)

open Current.PeriodFlow
variable [Nonempty X] {u : ℝ}

def flatFee (V : ℝ) (B : ℕ) (P : Profile B) (i N d t τ : ℕ) (s δ low : ℝ) :=
  (pinLimit P.a i d 0+1)*tunedBill V B P.n i N d t τ s δ low

theorem pin_rate (a : Levels) (i d : ℕ) :
    0 ≤ pinLimit a i d 0 + 1 := by
  have h := a.N_pos.trans_le (mult_bounds a i).2.2.1
  unfold pinLimit
  positivity

include C in
theorem flat_energy
    (g : RangeOK B N J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ)
    (w : tuned B P.n i N J d t τ s low)
    (edges : ∀ i, S.edge i ∈ G.edges)
    (L : List (List I)) (l : ∀ i ∈ L, G.Sweep S.edge i) (o : S.order = L.flatten)
    (rates : ∀ i, (p i).mass true = q) (hq : 0 < q) (v : q ≤ 1/128) (qd : q ≤ δ)
    (ql : q ≤ low) (hs : L.length*q ≤ s) (sl : s/2 ≤ L.length*q)
    (one : (S.circuit.deck p).OnePoint P.a (Sparse G B 2))
    (sect : ∀ D : Probe I X, D.C = S → D.Sectioned G N f)
    (A : Finset X) :
    (joint p).E (fun z => scatter (turn S z) A (PeriodFlow.block S z (row S.circuit.wiring
      (GateCharge.spatial S.circuit f) z))) ≤ flatFee (vol X) B P i N d t τ s δ low := by
  obtain ⟨U,e,h,b⟩ := select_energy C S p g P room dt cost w edges L l o rates hq v qd ql
    hs sl one sect A
  have size : ((U \ A).card:ℝ)+1 ≤ pinLimit P.a i d 0+1 := by
    rw [card_sdiff_of_subset e,Nat.cast_sub (card_le_card e)]
    unfold pinLimit at h ⊢
    push_cast
    linarith only [h]
  have nn := pin_rate P.a i d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b nn)
  rw [← Law.const_mul]
  exact Law.mono _ fun z => (coarsen _ (turn S z) e size).trans
    (mul_le_mul_of_nonneg_left (spatial_scatter S z U _) nn)

end Wind
end Gap

end PD3
