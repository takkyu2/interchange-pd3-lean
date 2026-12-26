module

public import PD3.MatchContact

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

variable {P Q : List (Tick s m)}

theorem earlier_gate (g : Regular x) (b : tick i = a)
    (h : x.1.2.1 i = true) (e : P ++ a::Q = ticks s m) :
    ∃ l : List (Indices 3 n s m), earlier (table n s m) i = P.flatMap (row n) ++ l ∧
      ∀ j ∈ l, x.1.2.1 j ≠ true := by
  obtain ⟨l,r,k⟩ := List.append_of_mem ((row_mem _ _).mpr b)
  have d : P.flatMap (row n) ++ l ++ i :: (r ++ Q.flatMap (row n)) = (table n s m).order := by
    rw [← whole_order,← e]
    simp only [List.flatMap_append,List.flatMap_cons,k,List.append_assoc,List.cons_append]
  refine ⟨l,earlier_eq _ d,?_⟩
  have v := row_flag g b h
  rw [k,List.filter_append,List.filter_cons,ite_eq_left h] at v
  have y := congrArg List.length v
  rw [List.length_append,List.length_cons,List.length_singleton] at y
  have u := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp
    (show (l.filter x.1.2.1).length = 0 by omega))
  exact u

theorem stamp_gate (g : Regular x) (b : tick i = a) (h : x.1.2.1 i = true)
    (e : P ++ a::Q = ticks s m) (z : Vec) :
    stamp (table n s m) (touchAt x z) i = hits (touchAt x z) (P.flatMap (row n)) := by
  obtain ⟨l,r,t⟩ := earlier_gate g b h e
  rw [stamp,r,hits_append,hits_none _ _ (fun j v w => t j v (contact_iff.mp w).1),add_zero]

theorem stamp_pair (r : Regular x) (f : Regular y) (e : See H x y)
    (b : Close R 0 z) (g : R+1 ≤ H) {k : Indices 3 t s m}
    (d : tick i = tick k) (l : x.1.2.1 i = true) (w : y.1.2.1 k = true) :
    stamp (table n s m) (touchAt x z) i = stamp (table t s m) (touchAt y z) k := by
  obtain ⟨P,Q,c⟩ := List.append_of_mem (ticks_mem (tick k))
  rw [stamp_gate r d l c.symm,stamp_gate f rfl w c.symm]
  exact count_sync r f e b g P

theorem idle_all (g : Regular x) (l : List (Indices 3 n s m))
    (k : ∀ j ∈ l, x.1.2.1 j ≠ true) (y : Point 3 n) :
    move (table n s m) x.1.2.2 l y = y := by
  rw [← flag_move g,List.filter_eq_nil_iff.mpr k,move_nil]

theorem phase_at (g : Regular x) (b : tick i = a)
    (h : x.1.2.1 i = true) (e : P ++ a::Q = ticks s m)
    (p : ℝ) (r : x.1.1.Nonempty) (z : Vec) :
    (i,place x z) ∈ (Harmonic.base p x.1).unmarked ↔ off x P z := by
  obtain ⟨l,r₀,t⟩ := earlier_gate g b h e
  obtain ⟨U,d⟩ := earlier_spec (table n s m) i
  have k := reverse_dead (table n s m) d x.1.2.2 x.1.1 (place x z)
  rw [cursor_at _ d,r₀,List.reverse_append,move_append,
    idle_all g _ (fun j v => t j (List.mem_reverse.mp v))] at k
  rw [off,follow_reverse g]
  unfold Probe.unmarked Probe.P Gap.pins
  rw [Harmonic.sites_base r]
  exact k

def Sound (A : Setup) (l : List (Indices 3 n s m)) (D : Depth) (R : ℕ) (x : Root n s m) :=
  Pool.usable A l x.1 ∧ Clear D R x ∧ ∀ z, Close R 0 z → place x z ∉ x.1.1

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}

theorem Sound.reg (h : Sound A l D R x) : Regular x :=
  regular h.2.1 h.1

theorem Sound.nonempty (h : Sound A l D R x) : x.1.1.Nonempty :=
  Harmonic.many_pins h.1.1

theorem dead_pair (r : Sound A l D R x) (f : Sound A L D R y) (e : See H x y)
    (v : Room D R H n t) (b : Close R 0 z)
    {k : Indices 3 t s m} (d : tick i = tick k)
    (u : x.1.2.1 i = true) (w : y.1.2.1 k = true) :
    (i,place x z) ∈ (sample A x.1).unmarked ↔ (k,place y z) ∈ (sample A y.1).unmarked := by
  obtain ⟨P,Q,c⟩ := List.append_of_mem (ticks_mem (tick k))
  have h : P.Sublist (ticks s m) := (show P.IsPrefix (ticks s m) from ⟨_,c.symm⟩).sublist
  exact (phase_at r.reg d u c.symm A.p r.nonempty z).trans
    ((off_agree r.reg f.reg e v r.2.1 f.2.1 b P h).trans
      (phase_at f.reg rfl w c.symm A.p f.nonempty z).symm)

end Gap.Sync

end PD3
