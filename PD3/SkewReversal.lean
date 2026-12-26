module

public import PD3.SkewBonds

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

def reverseSite (n : ℕ) : State n where
  toFun x := ⟨oneMirror n x.val,in_mirror x.property⟩
  invFun x := ⟨oneMirror n x.val,in_mirror x.property⟩
  left_inv _ := Subtype.ext (double_mirror n _)
  right_inv _ := Subtype.ext (double_mirror n _)

def reversePerm (σ : State n) := reverseSite n * σ * reverseSite n

theorem reversed (σ : State n) : Semiconj (reverseSite n) σ (reversePerm σ) := by
  intro x
  change _ = reverseSite n (σ (reverseSite n (reverseSite n x)))
  rw [show reverseSite n (reverseSite n x) = x from Subtype.ext (double_mirror n _)]

theorem reversed_box (s : ℝ) (n : ℕ) (ω : Ω) :
    restrictBox n (oneMirror n ∘ box s n ω ∘ oneMirror n) = reversePerm (physical s n ω) := by
  have b (x : Point 3 n) : (reverseSite n x).val = oneMirror n x.val := rfl
  refine restriction (σ := reversePerm (physical s n ω))
    (f := oneMirror n ∘ box s n ω ∘ oneMirror n) ?_
  intro x
  rw [reversePerm,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,b,value_physical,b]
  rfl

theorem reversal {Y : Type*} [MeasurableSpace Y] (hs : 0 < s) (n : ℕ)
    (F : State n → (Loc → Loc) → Y) :
    IdentDistrib (fun ω => F (physical s n ω) (lift s n ω))
      (fun ω => F (reversePerm (physical s n ω)) (oneNeg ∘ lift s n ω ∘ oneMirror n))
      (law 3 s) (law 3 s) := by
  simp_rw [← reversed_box]
  change IdentDistrib (fun ω => F (restrictBox n (box s n ω)) (lift s n ω)) _ _ _
  simp_rw [box_word]
  refine Axis.remap_law hs n _ (mirrored_inj n) (mirrored_mem n)
    (fun w => F (restrictBox n (execute n w)) (wordLift n w))
    (fun w => F (restrictBox n (oneMirror n ∘ execute n w ∘ oneMirror n))
      (oneNeg ∘ wordLift n w ∘ oneMirror n)) ?_
  intro w hw
  have h (x : Loc) := mirrored_word hw (oneMirror n x)
  simp only [double_mirror n _] at h
  exact congrArg₂ F (congrArg (restrictBox n) (funext fun x => (h x).1))
    (funext fun x => (h x).2)

theorem reflected_skew (hs : 0 < s) (P : Finset (Point 3 n)) :
    IdentDistrib (skew s n (P.image (reverseSite n)) 0 1)
      (fun ω => arcSquares (physical s n ω) P (stepAt s n ω 0 - stepAt s n ω 1))
      (law 3 s) (law 3 s) := by
  let F (σ : State n) (f : Loc → Loc) := arcSquares σ (P.image (reverseSite n))
    (fun x => (f x.val 0 : ℝ)/Real.sqrt (V n) + (f x.val 1 : ℝ)/Real.sqrt (V n))
  have a := reversal hs n F
  have h (σ : State n) (u : Loc → Loc) :
      F (reversePerm σ) (oneNeg ∘ u ∘ oneMirror n) = arcSquares σ P
        (fun x => (u x.val 0:ℝ) / Real.sqrt (V n) - (u x.val 1:ℝ)/Real.sqrt (V n)) := by
    unfold F
    rw [relabel_squares (reversed σ)]
    congr 1
    funext z
    have b : (reverseSite n z).val = oneMirror n z.val := rfl
    simp [b,double_mirror n _,oneNeg,sub_eq_add_neg,neg_div]
  simp only [h] at a
  exact a

theorem reflected_sum (hs : 0 < s) (P : Finset (Point 3 n)) :
    (∫ ω, skew s n P 0 1 ω ∂law 3 s) +
    (∫ ω, skew s n (P.image (reverseSite n)) 0 1 ω ∂law 3 s) =
    2 * ((∫ ω, axial s n P 0 ω ∂law 3 s) + ∫ ω, axial s n P 1 ω ∂law 3 s) := by
  have a := reflected_skew hs P
  rw [a.integral_eq,← integral_add (skew_int hs ..) (a.integrable_snd (skew_int hs ..)),
    ← integral_add (axial_int hs ..) (axial_int hs ..),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [skew,axial,arcSquares,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [tailFlow,Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib]
  ring

theorem choose_invariant (p : ℝ) (g : State n) (F : Finset (Point 3 n) → ℝ) :
    (chooseSet _ p).E (fun P => F (P.image g)) = (chooseSet _ p).E F := by
  have y : (chooseSet (Point 3 n) p).image (Finset.image g) = chooseSet _ p :=
    marks_image (fun _ => Law.coin p) (fun _ => Law.coin p) g g.injective (fun _ => rfl)
      fun z h => False.elim (h (g.surjective z))
  conv_rhs => rw [← y, Law.image_E]

theorem skew_average (hs : 0 < s) (p : ℝ) (n : ℕ) :
    ((chooseSet (Point 3 n) p).E fun P => ∫ ω, skew s n P 0 1 ω ∂law 3 s) =
      2 * Pin.mean s p n 0 := by
  have a := Law.congr (chooseSet (Point 3 n) p) (reflected_sum hs)
  simp only [Law.add,Law.const_mul,axial_mean hs] at a
  rw [choose_invariant p (reverseSite n) (fun P => ∫ ω, skew s n P 0 1 ω ∂law 3 s),
    choose_invariant p (Axis.site 0 n) (costPower s n 1),
    choose_invariant p (Axis.site 1 n) (costPower s n 1)] at a
  rw [← bern_mean hs,bernMoment]
  linarith only [a]

end Pin

end PD3
