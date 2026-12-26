module

public import PD3.PinAxisMoment

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current MeshLift
namespace Pin
open Marks Gap Gap.Wind VectorOrder ProbabilityTheory
set_option synthInstance.maxSize 512
variable {s K p H : ℝ} {n m r j : ℕ} {d e : Fin 3} {P : Finset (Point 3 n)} {ω : Ω}

def oneMirror (n : ℕ) (x : Loc) : Loc :=
  fun i => if i = 1 then lo n + hi n - x i else x i

theorem double_mirror (n : ℕ) : Involutive (oneMirror n) := by
  intro x
  ext i
  by_cases a : i = 1 <;> simp [oneMirror,a]

theorem in_mirror {x : Loc} (h : x ∈ sites 3 n) : oneMirror n x ∈ sites 3 n := by
  refine sites_mem.mpr fun i => ?_
  have b := sites_mem.mp h i
  dsimp only [oneMirror]
  split <;> omega

def mirrored (n : ℕ) (e : Bond3) :=
  if e ∈ bonds 3 n then (oneMirror n (if e.2 = 1 then endpoint n e else e.1),e.2) else e

theorem mirrored_mem (n : ℕ) (e : Bond3) (he : e ∈ bonds 3 n) : mirrored n e ∈ bonds 3 n := by
  rw [mirrored,ite_eq_left he,bonds_mem]
  apply in_mirror
  split
  · exact lands he
  exact bonds_mem.mp he

theorem mirrored_end {e : Bond3} (he : e ∈ bonds 3 n) :
    endpoint n (mirrored n e) = oneMirror n (if e.2 = 1 then e.1 else endpoint n e) := by
  rw [mirrored,ite_eq_left he]
  ext i
  have b := sites_mem.mp (bonds_mem.mp he) e.2
  by_cases h : e.2 = 1
  · rw [ite_eq_left h,ite_eq_left h]
    by_cases a : i = e.2
    · subst i
      simp only [oneMirror,endpoint,nextCoord,h,↓reduceIte] at *
      split_ifs <;> omega
    have z : i ≠ 1 := by rwa [h] at a
    simp [oneMirror,endpoint,a,z]
  rw [ite_eq_right h,ite_eq_right h]
  by_cases a : i = e.2
  · subst i
    simp [oneMirror,endpoint,h]
  simp [oneMirror,endpoint,a]

theorem mirrored_inj (n : ℕ) : Injective (mirrored n) := by
  apply Involutive.injective
  intro e
  by_cases he : e ∈ bonds 3 n
  · rw [mirrored,ite_eq_left (mirrored_mem _ _ he),mirrored_end he,mirrored,ite_eq_left he]
    by_cases a : e.2 = 1 <;> simp only [a,↓reduceIte,double_mirror n _,Prod.mk.eta]
    exact Prod.ext rfl a.symm
  simp [mirrored,he]

def oneNeg (x : Loc) : Loc := fun i => if i = 1 then -x i else x i

theorem mirrored_jump {e : Bond3} (he : e ∈ bonds 3 n) (x : Loc) :
    jump n (mirrored n e) (oneMirror n x) = oneNeg (jump n e x) := by
  rw [jump,mirrored_end he,mirrored,ite_eq_left he,jump]
  have ip := (double_mirror n).injective
  ext i
  by_cases h : e.2 = 1
  · simp only [h,↓reduceIte,ip.eq_iff,oneNeg,Pi.sub_apply,ite_apply,step,Pi.zero_apply]
    split_ifs <;> simp_all
  simp only [h,↓reduceIte,ip.eq_iff,oneNeg,Pi.sub_apply,ite_apply,step,Pi.zero_apply]
  by_cases a : i = 1
  · have v : (1 : Fin 3) ≠ e.2 := Ne.symm h
    simp [a,v]
  simp [a]

theorem mirrored_word {w : List Bond3} (hw : ∀ e ∈ w, e ∈ bonds 3 n) (x : Loc) :
    execute n (w.map (mirrored n)) (oneMirror n x) = oneMirror n (execute n w x) ∧
    wordLift n (w.map (mirrored n)) (oneMirror n x) = oneNeg (wordLift n w x) := by
  induction w generalizing x with
  | nil => exact ⟨rfl,by ext; simp [oneNeg,wordLift]⟩
  | cons e w ih =>
    have he := hw _ (List.mem_cons_self ..)
    let y := Equiv.swap e.1 (endpoint n e) x
    have m : Equiv.swap (mirrored n e).1 (endpoint n (mirrored n e)) (oneMirror n x) =
        oneMirror n y := by
      rw [mirrored_end he,mirrored,ite_eq_left he]
      by_cases a : e.2 = 1
      · rw [ite_eq_left a,ite_eq_left a,Equiv.swap_comm]
        simp only [y,Equiv.swap_apply_def,(double_mirror n).injective.eq_iff,apply_ite (oneMirror n)]
      rw [ite_eq_right a,ite_eq_right a]
      simp only [y,Equiv.swap_apply_def,(double_mirror n).injective.eq_iff,apply_ite (oneMirror n)]
    obtain ⟨r,t⟩ := ih (fun _ h => hw _ (List.mem_cons_of_mem e h)) y
    rw [List.map_cons,wordLift,wordLift,m,mirrored_jump he,t]
    refine ⟨?_,by ext i; by_cases a : i = 1 <;> simp [oneNeg,a,y,add_comm]⟩
    change execute n (w.map (mirrored n))
      (Equiv.swap (mirrored n e).1 (endpoint n (mirrored n e)) (oneMirror n x)) = _
    rw [m]
    exact r

end Pin

end PD3
