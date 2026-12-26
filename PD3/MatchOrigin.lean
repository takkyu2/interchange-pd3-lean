module

public import PD3.MatchDeviation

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

def firstAt (A : Setup) (x : Root n s m) (z : Vec) : Vertex n s m :=
  ((sample A x.1).i₀,place x z)

theorem first_dead (a : Sound A l D R x) (z : Vec) :
    firstAt A x z ∈ (sample A x.1).unmarked ↔ place x z ∈ asleep x.1 := by
  have t := reverse_dead (table n s m) (P := []) (Q := (table n s m).order) rfl
    x.1.2.2 x.1.1 (place x z)
  rw [List.reverse_nil,move_nil] at t
  unfold Probe.unmarked Probe.P Gap.pins Pool.sample
  rw [Harmonic.sites_base a.nonempty]
  exact t

theorem first_record (a : Sound A l D R x) (h : Close R 0 z)
    (g : place x z ∉ asleep x.1) (α : Fin 3) :
    signal A l α x z 0 = electric A α x.1 (firstAt A x z) - Pool.anchor A l α x := by
  have q := signal_read a h α (table n s m).circuit.first
  rw [index,first_stamp] at q
  refine q.trans ?_
  change relative (sample A x.1) (direction α) _ (firstAt A x z) = _
  rw [relative,ite_eq_right (mt (first_dead a z).mp g)]

theorem Uses.first_bound (u : P.Uses D R ω l x) (b : P.Bounded) (q : P.Near R)
    (h : Close R 0 z) (g : place x z ∉ asleep x.1) (α : Fin 3) :
    |P.render α ω x (firstAt P.setup x z) - P.mix (P.slopeAt α z) ω| ≤
      2 * avg P.prob P.window (P.spreadAt α z) ω := by
  have t := u.imprint h α (table n s m).circuit.first
  have j : ((table n s m).circuit.first,place x z) ∉ (sample P.setup x.1).unmarked :=
    mt (first_dead u.2.1 z).mp g
  rw [ite_eq_right j] at t
  rw [firstAt]
  change |P.render α ω x ((table n s m).circuit.first,place x z) - _| ≤ _
  rw [t,Panel.project,index,first_stamp]
  unfold mix
  rw [← filtered_sub]
  have p := P.mix_control b (ω := ω) (f := fun y => P.recorded α z 0 y - P.slopeAt α z y)
    (g := fun _ => 0) (h := P.spreadAt α z) (fun _ => distance_nn ..)
  rw [mix_const,abs_zero,zero_add] at p
  refine p ?_
  intro y k v
  have a := (u.1 y v).1
  have r := mt (phase_zero u.2.1.reg a.reg (u.see k) (u.room v) u.2.1.2.1 a.2.1
    (h.mono (by omega))).mpr g
  rw [sub_zero,recorded,first_record a h r,slopeAt,sub_sub_sub_cancel_right]
  exact (q y v _ h a.1 _ (mt (first_dead a z).mp r)).2 α

open Canopy

def reference (A : Setup) (l : List (Indices 3 n s m)) (x : Root n s m) :=
  (route A l x.1).1 x.2

def locationBound (A : Setup) (l : List (Indices 3 n s m)) (x : Root n s m) :=
  (tor n).dist x.2 (reference A l x)

theorem reference_info (a : Ready A l) (q : Sound A l D R x) (z : Vec) :
    let y := moveRoot z x
    reference A l y ∉ asleep x.1 ∧
      locationBound A l y ≤ Canopy.width A.B (A.B^A.r) (reachAt A l y+1)+16 := by
  intro y
  have m := ((chosen a q.1).2 y.2).2.1.2 y.2
    (((tor n).self y.2).le.trans (Nat.zero_le _))
  obtain ⟨h,u,t,_,b⟩ := m
  refine ⟨?_,(world n).triangle t b⟩
  let j := offset x.2 (reference A l y)
  have e : place x j = reference A l y := place_offset x _
  rw [← e,← first_dead q]
  unfold Probe.unmarked Probe.P Gap.pins Pool.sample
  rw [Harmonic.sites_base q.nonempty]
  rw [Harmonic.barriers_base q.nonempty] at h
  unfold firstAt
  rw [e]
  exact (clear_site h).1

theorem Uses.target_site (u : P.Uses D R ω l x) (a : Ready P.setup l)
    (z : Vec) (d : locationBound P.setup l (moveRoot z x) ≤ M) :
    ∃ v, Close M z v ∧ place x v ∉ asleep x.1 ∧
      firstAt P.setup x v =
        ((sample P.setup x.1).i₀,reference P.setup l (moveRoot z x)) := by
  let y := moveRoot z x
  let c := reference P.setup l y
  let k := offset y.2 c
  have e : Close M 0 k := (offset_bound _ _).mono d
  have t : place x (k+z) = c := by
    rw [place,← at_add]; exact place_offset y c
  refine ⟨k+z,by simpa only [zero_add] using e.translate z,?_,?_⟩
  · rw [t]; exact (reference_info a u.2.1 z).1
  rw [firstAt,t]

end Panel
end Gap.Sync

end PD3
