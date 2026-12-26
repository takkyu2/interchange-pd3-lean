module

public import PD3.GramBasis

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
  {I : Type} [Fintype I] [DecidableEq I] {x : I → Point 3 n} {R : ℕ → ℕ}

def stepAt (s : ℝ) (n : ℕ) (ω : Ω) (d : Fin 3) (z : Point 3 n) :=
  (lift s n ω z.val d : ℝ) / Real.sqrt (V n)

def axial (s : ℝ) (n : ℕ) (P : Finset (Point 3 n)) (d : Fin 3) (ω : Ω) :=
  arcSquares (physical s n ω) P (stepAt s n ω d)

def skew (s : ℝ) (n : ℕ) (P : Finset (Point 3 n)) (d e : Fin 3) (ω : Ω) :=
  arcSquares (physical s n ω) P (stepAt s n ω d + stepAt s n ω e)

def bilinear (s : ℝ) (n : ℕ) (P : Finset (Point 3 n)) (d e : Fin 3) (ω : Ω) :=
  ∑ z ∈ P, tailFlow (physical s n ω) P (stepAt s n ω d) z *
    tailFlow (physical s n ω) P (stepAt s n ω e) z

theorem axial_first (s : ℝ) (n : ℕ) (P : Finset (Point 3 n)) :
    axial s n P 0 = costAt s n P := by
  funext ω
  simp only [axial,costAt,fixed_quad,arcSquares,tailFlow,stepAt,← sum_div,div_pow,
    Real.sq_sqrt (V_pos n).le]

theorem axial_nn : 0 ≤ axial s n P d ω := sum_nonneg fun _ _ => sq_nonneg _

theorem skew_nn : 0 ≤ skew s n P d e ω := sum_nonneg fun _ _ => sq_nonneg _

theorem skew_polar (s : ℝ) (n : ℕ) (P : Finset (Point 3 n)) (d e : Fin 3) (ω : Ω) :
    skew s n P d e ω = axial s n P d ω + axial s n P e ω + 2*bilinear s n P d e ω := by
  unfold skew axial arcSquares bilinear
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [tailFlow,Pi.add_apply,sum_add_distrib]
  ring

theorem skew_upper : skew s n P d e ω ≤ 2 * axial s n P d ω + 2 * axial s n P e ω := by
  unfold skew axial arcSquares
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have l : ∀ a b : ℝ, (a+b)^2 ≤ 2*a^2 + 2*b^2 :=
    fun a b => by linarith only [sq_nonneg (a-b)]
  simp only [tailFlow,Pi.add_apply,sum_add_distrib]
  exact l _ _

theorem relabel_squares {X : Type} [Fintype X] [DecidableEq X]
    {α β g : Equiv.Perm X} (h : Semiconj g α β) (P : Finset X) (w : X → ℝ) :
    arcSquares β (P.image g) w = arcSquares α P (w ∘ g) := by
  rw [arcSquares,arcSquares,sum_image g.injective.injOn]
  refine sum_congr rfl fun i hi => ?_
  have l (j : ℕ) : j ≤ lag β (P.image g) (g i) ↔ j ≤ lag α P i := by
    rw [Splice.no_pin (mem_image_of_mem g hi),Splice.no_pin hi]
    simp only [← (h.iterate_right _).eq,mem_image,g.injective.eq_iff,exists_eq_right]
  have e := le_antisymm ((l _).mp le_rfl) ((l _).mpr le_rfl)
  simp only [tailFlow,e,← (h.iterate_right _).eq,comp_apply]

theorem axial_iso (hs : 0 < s) (P : Finset (Point 3 n)) (d : Fin 3) :
    IdentDistrib (costAt s n (P.image (Axis.site d n))) (axial s n P d) (law 3 s) (law 3 s) := by
  let g := Axis.site d n
  let F (σ : State n) (u : Loc → Loc) :=
    arcSquares σ (P.image g) (fun z => (u z.val 0 : ℝ)/Real.sqrt (V n))
  have y := Axis.observation_iso hs n d F
  have l (σ : State n) (u : Loc → Loc) :
      F (Axis.perm d σ) (Axis.conjugate d u) =
        arcSquares σ P (fun z => (u z.val d:ℝ) / Real.sqrt (V n)) := by
    have h : Semiconj g σ (Axis.perm d σ) := fun _ => (Axis.perm_site ..).symm
    unfold F
    rw [relabel_squares h]
    congr 1
    funext z
    simp only [Axis.conjugate,comp_apply,g,Axis.site_coe,Axis.rot_twice]
    simp only [Axis.rot,Axis.first]
  simp only [l] at y
  rw [← axial_first]
  exact y

end Pin

end PD3
