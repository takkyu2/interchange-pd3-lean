module

public import PD3.MatchRepeat
public import PD3.MatchStamp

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

def touchAt (x : Root n s m) (z : Vec) (i : Indices 3 n s m) : Bool :=
  decide (x.1.2.1 i = true ∧ ((table n s m).edge i).Touch (place x z))

theorem contact_iff :
    touchAt x z i = true ↔ x.1.2.1 i = true ∧ ((table n s m).edge i).Touch (place x z) :=
  decide_eq_true_iff

def Contact (x : Root n s m) (z : Vec) (a : Tick s m) :=
  ∃ i, tick i = a ∧ touchAt x z i = true

theorem touch_gate (y : Root t s m) (a : Tick s m) (p : z = u ∨ z = stride d 1 + u) :
    ((table t s m).edge (gate y a u d)).Touch (place y z) := by
  rw [Bond.Touch,gate_left,gate_right]
  exact p.imp (congrArg _) (congrArg _)

set_option maxHeartbeats 700000 in
theorem contact_forward (e : See H x y) (b : Close R 0 z) (g : R+1 ≤ H)
    (h : Contact x z a) : Contact y z a := by
  obtain ⟨i,rfl,h⟩ := h
  obtain ⟨w,p⟩ := contact_iff.mp h
  obtain ⟨u,d,c,f,r⟩ := gate_incidence x z i p
  refine ⟨gate y (tick i) u d,gate_tick y _ _ _,contact_iff.mpr ⟨?_,touch_gate y (tick i) f⟩⟩
  exact ((e.one (b.extend c g) (tick i) d).1).symm.trans ((congrArg x.1.2.1 r).trans w)

theorem contact_pair (e : See H x y) (b : Close R 0 z) (g : R+1 ≤ H) (a : Tick s m) :
    Contact x z a ↔ Contact y z a :=
  ⟨contact_forward e b g,contact_forward e.symm b g⟩

theorem contact_count (g : Regular x) (z : Vec) (a : Tick s m) :
    hits (touchAt x z) (row n a) = if Contact x z a then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨i,b,e⟩ := h
    have l := row_flag g b (contact_iff.mp e).1
    have v : ((row n a).filter x.1.2.1).filter (touchAt x z) =
        (row n a).filter (touchAt x z) := by
      rw [List.filter_filter]
      refine congrArg (fun f => (row n a).filter f) (funext fun k => ?_)
      by_cases p : touchAt x z k = true
      · simp [p,(contact_iff.mp p).1]
      simp [Bool.eq_false_iff.mpr p]
    rw [hits,← v,l]
    simp [e]
  rename_i h
  exact hits_none _ _ (fun i u v => h ⟨i,(row_mem _ _).mp u,v⟩)

theorem count_sync (r : Regular x) (f : Regular y) (e : See H x y)
    (b : Close R 0 z) (g : R+1 ≤ H) (L : List (Tick s m)) :
    hits (touchAt x z) (L.flatMap (row n)) = hits (touchAt y z) (L.flatMap (row t)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons,List.flatMap_cons,hits_append,hits_append,ih,
      contact_count r,contact_count f,contact_pair e b g a]

theorem whole_order (n : ℕ) (s : ℝ) (m : ℕ) :
    (ticks s m).flatMap (row n) = (table n s m).order := rows_order n s m

theorem all_sync (r : Regular x) (f : Regular y) (e : See H x y)
    (b : Close R 0 z) (g : R+1 ≤ H) :
    hits (touchAt x z) (table n s m).order = hits (touchAt y z) (table t s m).order := by
  rw [← whole_order,← whole_order]
  exact count_sync r f e b g _

end Gap.Sync

end PD3
