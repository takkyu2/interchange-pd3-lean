module

public import PD3.PinPolar
public import PD3.BernConcentration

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

theorem axial_int (hs : 0 < s) (P : Finset (Point 3 n)) (d : Fin 3) :
    Integrable (axial s n P d) (law 3 s) := by
  apply (axial_iso hs P d).integrable_snd
  simpa only [pow_one] using costAt_int hs n 1 (P.image (Axis.site d n))

theorem axial_mean (hs : 0 < s) (P : Finset (Point 3 n)) (d : Fin 3) :
    (∫ ω, axial s n P d ω ∂law 3 s) = costPower s n 1 (P.image (Axis.site d n)) := by
  simpa only [costPower,pow_one] using (axial_iso hs P d).integral_eq.symm

theorem axial_loss (hs : 0 < s) (P : Finset (Point 3 n)) (d : Fin 3) (K : ℝ) :
    Integrable (fun ω => (axial s n P d ω - K)^2) (law 3 s) ∧
    (∫ ω, (axial s n P d ω-K)^2 ∂law 3 s) =
      ∫ ω, (costAt s n (P.image (Axis.site d n)) ω - K)^2 ∂law 3 s := by
  have y := (axial_iso hs P d).comp
    (show Measurable (fun t : ℝ => (t-K)^2) by fun_prop)
  exact ⟨y.integrable_snd (costLoss_int hs _ _ _).1,y.integral_eq.symm⟩

theorem axial_bern (hs : 0 < s) (p : ℝ) (n : ℕ) (d : Fin 3) (K : ℝ) :
    ((chooseSet (Point 3 n) p).E fun P => ∫ ω, (axial s n P d ω-K)^2 ∂law 3 s) =
      bernLoss s p n K := by
  let g := Axis.site d n
  have y : (chooseSet (Point 3 n) p).image (Finset.image g) = chooseSet _ p :=
    marks_image (fun _ => Law.coin p) (fun _ => Law.coin p) g g.injective (fun _ => rfl)
      fun z h => False.elim (h (g.surjective z))
  simp_rw [fun P => (axial_loss hs P d K).2]
  unfold bernLoss
  conv_rhs => rw [← y, Law.image_E]

theorem skew_meas (s : ℝ) (P : Finset (Point 3 n)) (d e : Fin 3) :
    Measurable (skew s n P d e) :=
by
  let F (σ g : Loc → Loc) : ℝ := arcSquares (restrictBox n σ) P
    (fun z => (g z.val d:ℝ)/Real.sqrt (V n) + (g z.val e:ℝ)/Real.sqrt (V n))
  change Measurable (fun ω => F (box s n ω) (lift s n ω))
  exact measurable_obs s n (fun _ => F)

theorem skew_int (hs : 0 < s) (P : Finset (Point 3 n)) (d e : Fin 3) :
    Integrable (skew s n P d e) (law 3 s) := by
  refine (((axial_int hs P d).const_mul 2).add ((axial_int hs P e).const_mul 2)).mono'
    (skew_meas ..).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg skew_nn]
  exact skew_upper

theorem skew_mean_le (hs : 0 < s) (P : Finset (Point 3 n)) (d e : Fin 3) :
    (∫ ω, skew s n P d e ω ∂law 3 s) ≤
      2*costPower s n 1 (P.image (Axis.site d n)) + 2*costPower s n 1 (P.image (Axis.site e n)) := by
  have a := (axial_int hs P d).const_mul (2:ℝ)
  have b := (axial_int hs P e).const_mul (2:ℝ)
  rw [← axial_mean hs,← axial_mean hs,← integral_const_mul,← integral_const_mul,← integral_add a b]
  exact integral_mono (skew_int hs P d e) (a.add b) fun _ => skew_upper

end Pin

end PD3
