module

public import PD3.VectorAssess

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace VectorOrder
open Gap Gap.Wind Marks Pulse Pin TraceArc MarkedCurrent PD3.Dyadic Real
set_option synthInstance.maxSize 512
variable {s H L ε : ℝ} {n r m : ℕ} {d : Fin 3} {ω : Ω} {σ : State n}
  {I : Type} [Fintype I] [DecidableEq I]

def vectorGap (s : ℝ) (n r : ℕ) (f : Test I) (ω : Ω) :=
  vectorDelta (physical s n ω) r (axisTrue s n ω) f

theorem vectorDelta_price {f : Test I} (h : Small f L)
    (σ : State n) (r : ℕ) (g : Fin 3 → Point 3 n → Point 3 n → ℝ) : |vectorDelta σ r g f| ≤ 2*L := by
  refine (abs_mean _ ?_).trans_eq (Law.const ..)
  intro x
  exact (abs_sub ..).trans ((add_le_add
    ((abs_mean _ fun ρ => h ..).trans_eq (Law.const ..)) (h ..)).trans_eq (two_mul L).symm)

theorem vectorGap_int {f : Test I} (h : Small f L) (s : ℝ) (n r : ℕ) :
    Integrable (vectorGap s n r f) (law 3 s) := by
  have a : Measurable (vectorGap s n r f) := measurable_obs s n fun _ ρ g =>
    vectorDelta (restrictBox n ρ) r (fun d x _ => (g x.val d:ℝ) / √(V n)) f
  exact (integrable_const (2*L)).mono' a.aestronglyMeasurable (ae_of_all _ fun ω =>
    by rw [Real.norm_eq_abs]; exact vectorDelta_price h ..)


theorem vectorGap_eq (f : Test I) (r : ℕ) (z : ∀ d, peak s n d ω ≤ rangeStep n) :
    vectorGap s n r f ω = vectorDelta (physical s n ω) r (axisValue n) f := by
  have eq (d : Fin 3) : Marks.flow (physical s n ω) (axisTrue s n ω d) =
      Marks.flow (physical s n ω) (axisValue n d) := by
    funext x
    exact (axis_decode (z d) x).symm
  have u (x : I → Point 3 n) : offer x r f (axisTrue s n ω) (physical s n ω) =
      offer x r f (axisValue n) (physical s n ω) := by
    funext ρ
    simp only [offer,receipt,outgoing,eq]
  simp only [vectorGap,vectorDelta,u]

def badLeg (s : ℝ) (n : ℕ) (ω : Ω) := ∑ d, Axis.large s n d ω

theorem badLeg_int (hs : 0 < s) (n : ℕ) :
    Integrable (badLeg s n) (law 3 s) :=
  integrable_finsetSum _ fun d _ => (Axis.large_law hs n d).integrable_snd (large_int ..)

theorem badLeg_mean (hs : 0 < s) (n : ℕ) :
    (∫ ω, badLeg s n ω ∂law 3 s) = 3 * ∫ ω, largeLeg s n ω ∂law 3 s := by
  unfold badLeg
  rw [integral_finsetSum _ (fun d _ => (Axis.large_law hs n d).integrable_snd (large_int ..))]
  simp only [← (Axis.large_law hs n _).integral_eq,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin]
  norm_num

theorem vectorGap_compare (hs : 0 < s) (hL : 0 ≤ L) {f : Test I} (b : Small f L)
    (r : ℕ) (v : logSide n ^ 2 ≤ rangeStep n) :
    |(∫ ω, vectorGap s n r f ω ∂law 3 s) -
      (spatialLaw s n).E (fun σ => vectorDelta σ r (axisValue n) f)| ≤
        12*L * ∫ ω, largeLeg s n ω ∂law 3 s := by
  have i := vectorGap_int b s n r
  have j := state_integrable s n (fun σ => vectorDelta σ r (axisValue n) f)
  rw [show (12:ℝ)*L = 4*L*3 by ring, mul_assoc,← badLeg_mean hs,
    spatial_E,← integral_sub i j,← integral_const_mul]
  refine (abs_integral_le_integral_abs ..).trans
    (integral_mono (i.sub j).abs ((badLeg_int hs n).const_mul _) ?_)
  intro ω
  dsimp only
  have z (d : Fin 3) : 0 ≤ Axis.large s n d ω := (ind_mem _).1
  by_cases h : ∀ d, peak s n d ω ≤ logSide n ^ 2
  · rw [vectorGap_eq _ _ (fun d => (h d).trans v),sub_self,abs_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun d _ => z d)
  push Not at h
  obtain ⟨d,t⟩ := h
  have a : 1 ≤ badLeg s n ω := by
    have g := single_le_sum (f := fun d => Axis.large s n d ω) (fun d _ => z d) (mem_univ d)
    rwa [Axis.large,ind_true t] at g
  refine (abs_sub ..).trans ((add_le_add (vectorDelta_price b ..) (vectorDelta_price b ..)).trans
    (le_trans ?_ (le_mul_of_one_le_right (by positivity) a)))
  linarith

end VectorOrder

end PD3
