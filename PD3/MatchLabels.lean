module

public import PD3.MatchRender

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

abbrev Label (R : ℕ) (s : ℝ) (m : ℕ) := (Cube R × Button s m) × Bool

def mark (j : Label R s m) : Key s m :=
  ⟨(j.1.2.1,j.1.2.2.2),j.1.1.val,j.1.2.2.1⟩

def address (x : Root n s m) (j : Label R s m) := (mark j).start x j.2

theorem mark_inside (j : Label R s m) :
    (mark j).inside (R+1) :=
  (mark j).around (r := false) (in_cube.mp j.1.1.property)

theorem label_of (k : Key s m) (w : Close R 0 k.origin) (r : Bool) :
    ∃ j : Label R s m, mark j = k ∧ j.2 = r :=
  ⟨((⟨k.origin,in_cube.mpr w⟩,(k.time.1,k.axis,k.time.2)),r),rfl,rfl⟩

theorem address_gate (x : Root n s m) (j : Label R s m) :
    (address x j).1 = indexAt x.2 0 j.1 := by
  rw [indexAt,add_zero]
  rfl

theorem address_inj (x : Root n s m) (b : 2*R < side n) :
    Injective (address (R := R) x) := by
  rintro ⟨j,r⟩ ⟨i,a⟩ h
  have q := congrArg Prod.fst h
  change (address x (j,r)).1 = (address x (i,a)).1 at q
  rw [address_gate,address_gate] at q
  have e : j = i := index_inj x.2 0 b q
  subst i
  let k := mark (j,r)
  have y : place x (k.pos r) = place x (k.pos a) := congrArg Prod.snd h
  have n₀ : place x (k.pos false) ≠ place x (k.pos true) := by
    rw [← k.on_left,← k.on_right]
    exact Bond.ne _
  cases r <;> cases a <;> first | rfl | exact (n₀ y).elim | exact (n₀ y.symm).elim

theorem mark_root (c : Cube R) (j : Button s m) (r : Bool) (x : Root n s m) :
    address x ((c,j),r) = address (moveRoot c.val x)
      (((⟨0,in_cube.mpr (Close.refl 0 0)⟩ : Cube 0),j),r) := by
  refine Prod.ext ?_ ?_
  · rw [address_gate,address_gate,indexAt,indexAt]
    simp [moveRoot,at_zero]
  change place x ((mark ((c,j),r)).pos r) =
    place (moveRoot c.val x) ((mark (((⟨0,in_cube.mpr (Close.refl 0 0)⟩ : Cube 0),j),r)).pos r)
  cases r <;> simp [place,moveRoot,mark,Key.pos,at_add]

theorem cover_sum {U V : Type} [Fintype U] [Fintype V] (d : V → U)
    {f : U → ℝ} {g : V → ℝ} (p : ∀ v, 0 ≤ g v)
    (h : ∀ u, 0 < f u → ∃ v, d v = u ∧ f u ≤ g v) :
    ∑ u, f u ≤ ∑ v, g v := by
  have c (u : U) (v : V) : 0 ≤ if d v = u then g v else 0 := by split; exact p v; exact le_rfl
  refine le_trans (b := ∑ u, ∑ v, if d v = u then g v else 0) (sum_le_sum ?_) ?_
  · intro u _
    rcases le_or_gt (f u) 0 with b|b
    · exact b.trans (sum_nonneg fun v _ => c u v)
    obtain ⟨v,e,t⟩ := h u b
    exact (t.trans_eq (ite_eq_left e).symm).trans (single_le_sum (fun v _ => c u v) (mem_univ _))
  rw [sum_comm]
  simp

end Panel

end Gap.Sync

end PD3
