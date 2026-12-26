module

public import PD3.AxisLaw

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Axis
open ProbabilityTheory
set_option synthInstance.maxSize 512
variable {s : ℝ} {n k t r : ℕ} {ω : Ω} {d : Fin 3}

def swap (d : Fin 3) := Equiv.swap 0 d

@[simp] theorem twice (d i : Fin 3) : swap d (swap d i) = i :=
  Equiv.swap_apply_self 0 d i

@[simp] theorem first (d : Fin 3) : swap d 0 = d := Equiv.swap_apply_left ..

def rot (d : Fin 3) (x : Loc) : Loc := fun i => x (swap d i)

@[simp] theorem rot_twice (d : Fin 3) (x : Loc) : rot d (rot d x) = x := by
  ext; simp [rot]

theorem rot_inj (d : Fin 3) : Injective (rot d) := (show Involutive (rot d) from rot_twice d).injective

theorem rot_site (d : Fin 3) {x : Loc} (h : x ∈ sites 3 n) : rot d x ∈ sites 3 n :=
  sites_mem.mpr fun i => sites_mem.mp h (swap d i)

def turnEdge (d : Fin 3) (e : Bond3) : Bond3 := (rot d e.1, swap d e.2)

theorem turn_inj (d : Fin 3) : Injective (turnEdge d) := by
  apply Involutive.injective
  intro e
  simp [turnEdge]

theorem turn_mem (d : Fin 3) (e : Bond3) (h : e ∈ bonds 3 n) : turnEdge d e ∈ bonds 3 n :=
  bonds_mem.mpr (rot_site d (bonds_mem.mp h))

theorem swap_iff (d i j : Fin 3) : i = swap d j ↔ swap d i = j := by
  rw [← (swap d).injective.eq_iff,twice]

theorem turn_end (d : Fin 3) (n : ℕ) (e : Bond3) :
    endpoint n (turnEdge d e) = rot d (endpoint n e) := by
  ext i
  simp only [rot,endpoint,turnEdge,swap_iff]

theorem turn_jump (d : Fin 3) (n : ℕ) (e : Bond3) (x : Loc) :
    jump n (turnEdge d e) (rot d x) = rot d (jump n e x) := by
  rw [jump,jump,turn_end]
  ext i
  simp only [turnEdge,(rot_inj d).eq_iff,rot,Pi.sub_apply,ite_apply,step,swap_iff,Pi.zero_apply]

def conjugate (d : Fin 3) (f : Loc → Loc) := rot d ∘ f ∘ rot d

theorem turn_execute (d : Fin 3) (n : ℕ) (w : List Bond3) (x : Loc) :
    execute n (w.map (turnEdge d)) (rot d x) = rot d (execute n w x) ∧
    wordLift n (w.map (turnEdge d)) (rot d x) = rot d (wordLift n w x) := by
  induction w generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons e w ih =>
    let y := Equiv.swap e.1 (endpoint n e) x
    have m : Equiv.swap (turnEdge d e).1 (endpoint n (turnEdge d e)) (rot d x) = rot d y := by
      rw [turn_end]
      simp only [y,turnEdge,Equiv.swap_apply_def,(rot_inj d).eq_iff,apply_ite (rot d)]
    rw [List.map_cons,wordLift,wordLift,turn_jump,m,(ih y).2]
    refine ⟨?_,rfl⟩
    change execute n (w.map (turnEdge d))
      (Equiv.swap (turnEdge d e).1 (endpoint n (turnEdge d e)) (rot d x)) = _
    rw [m]
    exact (ih y).1

theorem clock_iso {Y : Type*} [MeasurableSpace Y] (hs : 0 < s)
    (n : ℕ) (d : Fin 3) (F : (Loc → Loc) → (Loc → Loc) → Y) :
    IdentDistrib (fun ω => F (box s n ω) (lift s n ω))
      (fun ω => F (conjugate d (box s n ω)) (conjugate d (lift s n ω))) (law 3 s) (law 3 s) := by
  simp_rw [box_word]
  refine remap_law hs n _ (turn_inj d) (turn_mem d)
    (fun w => F (execute n w) (wordLift n w))
    (fun w => F (conjugate d (execute n w)) (conjugate d (wordLift n w))) ?_
  intro w _
  have h (x : Loc) := turn_execute d n w (rot d x)
  simp only [rot_twice] at h
  exact congrArg₂ F (funext fun x => (h x).1) (funext fun x => (h x).2)

def site (d : Fin 3) (n : ℕ) : State n where
  toFun x := ⟨rot d x.val,rot_site d x.property⟩
  invFun x := ⟨rot d x.val,rot_site d x.property⟩
  left_inv _ := Subtype.ext (rot_twice ..)
  right_inv _ := Subtype.ext (rot_twice ..)

@[simp] theorem site_twice (d : Fin 3) (x : Point 3 n) : site d n (site d n x) = x :=
  Subtype.ext (rot_twice ..)

def perm (d : Fin 3) (σ : State n) := site d n * σ * site d n

@[simp] theorem perm_site (d : Fin 3) (σ : State n) (x : Point 3 n) :
    perm d σ (site d n x) = site d n (σ x) := by
  simp [perm,Equiv.Perm.mul_apply]

theorem site_coe (d : Fin 3) (x : Point 3 n) :
    (site d n x).val = rot d x.val := rfl

theorem physical_turn (d : Fin 3) (s : ℝ) (n : ℕ) (ω : Ω) :
    restrictBox n (conjugate d (box s n ω)) = perm d (physical s n ω) := by
  refine restriction (σ := perm d (physical s n ω)) (f := conjugate d (box s n ω)) ?_
  intro x
  rw [perm,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,site_coe,value_physical,site_coe]
  rfl



theorem observation_iso {Y : Type*} [MeasurableSpace Y] (hs : 0 < s) (n : ℕ)
    (d : Fin 3) (F : State n → (Loc → Loc) → Y) :
    IdentDistrib (fun ω => F (physical s n ω) (lift s n ω))
      (fun ω => F (perm d (physical s n ω)) (conjugate d (lift s n ω))) (law 3 s) (law 3 s) := by
  have a := clock_iso hs n d (fun f => F (restrictBox n f))
  simp only [physical_turn] at a
  exact a

theorem spatial_iso (hs : 0 < s) (n : ℕ) (d : Fin 3) (F : State n → ℝ) :
    (spatialLaw s n).E (fun σ => F (perm d σ)) = (spatialLaw s n).E F := by
  rw [spatial_E,spatial_E]
  exact (observation_iso hs n d (fun σ _ => F σ)).integral_eq.symm

theorem perm_iterate (d : Fin 3) (σ : State n) (x : Point 3 n) (t : ℕ) :
    (perm d σ)^[t] (site d n x) = site d n (σ^[t] x) :=
  ((show Semiconj (site d n) σ (perm d σ) from fun _ => (perm_site ..).symm).iterate_right t x).symm

theorem perm_long (d : Fin 3) (σ : State n) (x : Point 3 n) (t : ℕ) :
    Long (perm d σ) (site d n x) t ↔ Long σ x t := by
  simp only [Long,perm_iterate,ne_eq,(site d n).injective.eq_iff]



end Axis

end PD3
