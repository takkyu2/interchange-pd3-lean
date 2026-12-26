module

public import PD3.ScreenBound

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {π τ : Equiv.Perm S} {P U A : Finset S} {x y : S}
  {c : Wiring S G} {p : G → Law Bool} {w v : G → Bool} {g : S → S → ℝ}

def arcFlow (c : Wiring S G) (P : Finset S) (g : S → S → ℝ) (w : G → Bool) (x : S) :=
  tailFlow (c.perm w) P (row c g w) x

theorem reveal_row (d : A ⊆ P) (e : reveal c P A v = reveal c P A w) {z : S}
    (b : z ∈ screen (c.perm w) P A) : c.perm w z = c.perm v z :=
  output_eq c z w v fun i h =>
    (((screen_fiber c d w) v).mp e).1 i ((exposed_iff ..).mpr ⟨z,b,h⟩) |>.symm

theorem reveal_flow (d : A ⊆ P) (e : reveal c P A v = reveal c P A w) (g : S → S → ℝ)
    (h : x ∈ A) : arcFlow c P g v x = arcFlow c P g w x := by
  have y (z) (hz : z ∈ inputs (c.perm w) P x) := reveal_row d e (z := z) (screen_inputs h hz)
  obtain ⟨m,_,_⟩ := inputs_eq (pin_live _ (d h)) y
  have u (j : ℕ) (a : j ≤ lag (c.perm w) P x) : (c.perm v)^[j] x = (c.perm w)^[j] x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih (by omega)]
      exact (y _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)).symm
  rw [arcFlow,arcFlow,tailFlow,tailFlow,m]
  refine sum_congr rfl fun j hj => ?_
  rw [u j (Nat.le_of_lt_succ (mem_range.mp hj)),row,row,y _ (mem_image.mpr ⟨_,hj,rfl⟩)]

theorem reveal_dead (d : A ⊆ P) (e : reveal c P A v = reveal c P A w) (g : S → S → ℝ) :
    deadFlow c P g v = deadFlow c P g w := by
  have r : dead (c.perm v) P = dead (c.perm w) P := congrArg Prod.fst e
  unfold deadFlow totalFlow
  rw [r]
  refine sum_congr rfl fun z h => ?_
  rw [row,row,reveal_row d e (z := z) (mem_union_left _ h)]

end Current

end PD3
