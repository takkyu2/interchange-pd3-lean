module

public import PD3.Separation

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



theorem base_count (C : Chart 3 N G) : D.base.card = N^3 := by
  have b := D.base_sum (fun _ => 1)
  simp [C.volume] at b
  exact_mod_cast b

theorem border_size (U V : Finset (I × X)) :
    ((D.cut ∪ U ∪ V) \ D.unmarked).card ≤ D.P.card + U.card + V.card := by
  have k : (D.cut ∪ U ∪ V) \ D.unmarked ⊆ D.P ∪ U ∪ V := by
    intro z
    rw [Finset.mem_sdiff]
    simp only [mem_union,cut]
    tauto
  exact (card_le_card k).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    (card_union_le _ _) _))

namespace Window
variable {D} (v : D.Window G l h K low)
include v

omit [Fintype X] in
theorem face_size {T : Finset X} (c : T.card ≤ 2*N^2) :
    ((D.slit h T).card:ℝ) ≤ 2*N^2*K :=
  (v.slit_card T).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast c) v.bound)

omit [Fintype X] in
theorem face_entropy {T : Finset X} (c : T.card ≤ 2*N^2) :
    entropyBound (D.slit h T) ≤ Real.log (2*N^2*K+1) + 1 :=
  add_le_add_left (Real.log_le_log (by positivity) (add_le_add_left (v.face_size c) 1)) 1

theorem carrying_bound (C : Chart 3 N G) (n : 0 < N) (d : D.P.card ≤ N^2)
    {T U : Finset X} (c : T.card ≤ 2*N^2) (e : U.card ≤ 2*N^2) :
    carrying D.cut D.base D.unmarked (D.slit h T) (D.slit h U) (rate N) ≤
      (2+4*K)*N^2 := by
  have w : rate N * D.base.card = (N:ℝ) := by
    rw [D.base_count C,rate]
    push_cast
    field_simp
  have z := D.border_size (D.slit h T) (D.slit h U)
  have y : (↑D.P.card:ℝ) ≤ N^2 := by exact_mod_cast d
  have t : (N:ℝ) ≤ N^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) N
  unfold carrying
  rw [w]
  have j := Nat.cast_le (α := ℝ) |>.mpr z
  push_cast at j
  linarith only [j,t,y,v.face_size c,v.face_size e]

end Window
end Probe
end Gap

end PD3
