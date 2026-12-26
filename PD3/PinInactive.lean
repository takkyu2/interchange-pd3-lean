module

public import PD3.PinSkewCompare
public import PD3.Polarize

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
open Splice Two Blocks Detect Pulse TraceArc MarkedCurrent PD3.Dyadic

def dropped (S : Finset I) (y : I → ℝ) := Z (univ \ S) y

theorem dropped_eq (S : Finset I) (y : I → ℝ) : dropped S y = Z univ y - Z S y :=
  sum_sdiff_eq_sub (subset_univ _)

theorem dropped_nn (S : Finset I) (y : I → ℝ) : 0 ≤ dropped S y := Z_nn ..

theorem dropped_bound (s : ℝ) (n r : ℕ) (ω : Ω) (x : I → Point 3 n) :
    dropped (liveSet s n ω r x) (entries s n ω x) ≤
    (Fintype.card I:ℝ)*(shortCrest s n r ω + crest s n ω * ind (defect (physical s n ω) x r)) := by
  by_cases h : defect (physical s n ω) x r
  · rw [ind_true h,mul_one,mul_add]
    exact (Z_range _ s n ω x).2.trans (le_add_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg _) (short_bounds ..).1))
  rw [dropped_eq,Z_all (stable_roster h).1.1]
  exact (le_abs_self _).trans (pin_difference ..)

variable (I) in
theorem dropped_average (s : ℝ) (n r : ℕ) (ω : Ω) :
    0 ≤ Marks.incoming s n r (dropped (I := I)) ω ∧
    Marks.incoming s n r (dropped (I := I)) ω ≤ (Fintype.card I:ℝ) * debitPin I s n r ω := by
  unfold Marks.incoming
  let μ := batch I (Point 3 n)
  have a := μ.mono (dropped_bound (I := I) s n r ω)
  have b := μ.mono (fun x : I → Point 3 n => dropped_nn (liveSet s n ω r x) (entries s n ω x))
  rw [Law.const] at b
  simp only [Law.const_mul,Law.add,Law.const] at a
  exact ⟨b,a⟩

variable (I) in
theorem dropped_integral (hs : 0 < s) (d : Fin 3) (n r : ℕ) :
    Integrable (xComponent s n r d (dropped (I := I))) (law 3 s) ∧
    (∫ ω, xComponent s n r d (dropped (I := I)) ω ∂law 3 s) ≤
      (Fintype.card I:ℝ) * ∫ ω, debitPin I s n r ω ∂law 3 s := by
  have a := component_iso hs d n r (dropped (I := I))
  have b := (debitPin_int I hs n r).const_mul (Fintype.card I:ℝ)
  have c : Integrable (Marks.incoming s n r (dropped (I := I))) (law 3 s) := by
    refine b.mono' (incoming_meas ..).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (dropped_average ..).1]
    exact (dropped_average ..).2
  rw [← a.integral_eq,← integral_const_mul]
  exact ⟨a.integrable_snd c,integral_mono c b fun _ => (dropped_average ..).2⟩

theorem dropped_mix (S : Finset I) (a b : I → ℝ) :
    dropped S (a+b) ≤ 2*dropped S a + 2*dropped S b := by
  unfold dropped Z
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.add_apply]
  linarith only [sq_nonneg (a i-b i)]

omit [DecidableEq I] in
theorem skew_all (h : Injective x) (s : ℝ) (ω : Ω) (d e : Fin 3) :
    Z univ (fun i => xVector s n ω x i d + xVector s n ω x i e) =
      skew s n (pins x) d e ω := by
  rw [skew,arcSquares,Marks.pins,sum_image h.injOn,Z]
  let g (i : I) := (tailFlow (physical s n ω) (pins x)
    (stepAt s n ω d + stepAt s n ω e) (x i)) ^ 2
  refine Eq.trans ?_ (Equiv.sum_comp (Marks.order (physical s n ω) x).symm g)
  simp only [g,tailFlow,Pi.add_apply,sum_add_distrib,stepAt,xVector,receipt,outgoing,
    reward,paid,Marks.flow,axisTrue]

end Pin

end PD3
