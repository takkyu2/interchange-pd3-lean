module

public import PD3.CoarseIntegrate
public import PD3.CoarsePrefix
public import PD3.PortHighNet
public import PD3.PinAxisMoment

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

variable {D J : Finset I} {M t z m K θ : ℝ} {f : I → ℝ}

open Gap Gap.Wind Pin Pulse TraceArc MarkedCurrent PD3.Dyadic VectorOrder
variable {s ρ : ℝ} {n r k Q q₀ : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {P : Finset (Point 3 n)} {x : I → Point 3 n} {c : Bool}

open Gap.Conduct MeshLift
variable {L : ℝ}

def axisNet (s : ℝ) (n : ℕ) (P : Finset (Point 3 n)) (d : Fin 3) (ω : Ω) :=
  (∑ x ∈ dead (physical s n ω) P, stepAt s n ω d x)^2

theorem axisNet_eq (s : ℝ) (P : Finset (Point 3 n)) (d : Fin 3) (ω : Ω) :
    axisNet s n P d ω = actualNet s d P ω / V n := by
  simp only [axisNet,stepAt,← sum_div,div_pow,Real.sq_sqrt (V_pos n).le]
  rfl

theorem axisNet_four (hs : 0 < s) (P : Finset (Point 3 n)) (d : Fin 3) :
    Integrable (fun ω => axisNet s n P d ω ^ 4) (law 3 s) ∧
    (∫ ω, axisNet s n P d ω ^ 4 ∂law 3 s) =
      (∫ ω, actualNet s d P ω ^ 4 ∂law 3 s)/V n^4 := by
  simp only [axisNet_eq,div_pow,integral_div]
  exact ⟨(net_limit hs d P 4).1.div_const _,trivial⟩

theorem axial_four (hs : 0 < s) (P : Finset (Point 3 n)) (d : Fin 3) :
    Integrable (fun ω => axial s n P d ω ^ 4) (law 3 s) ∧
    (∫ ω, axial s n P d ω ^ 4 ∂law 3 s) =
      costPower s n 4 (P.image (Axis.site d n)) := by
  have h := (axial_iso hs P d).comp (show Measurable (fun a : ℝ => a^4) by fun_prop)
  exact ⟨h.integrable_snd (costAt_int hs _ _ _),h.integral_eq.symm⟩

theorem unpaid_upper (s : ℝ) (n : ℕ) (c : Bool) (P : Finset (Point 3 n)) (ω : Ω) :
    unpaid s n c P ω ≤ 2*(axisNet s n P 0 ω + axisNet s n P 1 ω) := by
  cases c
  · change axisNet s n P 0 ω ≤ _
    unfold axisNet
    nlinarith [sq_nonneg (∑ x ∈ dead (physical s n ω) P, stepAt s n ω 0 x),
      sq_nonneg (∑ x ∈ dead (physical s n ω) P, stepAt s n ω 1 x)]
  unfold unpaid axisNet
  simp only [signal,along,ite_true,sum_add_distrib]
  exact sq_split ..

theorem observed_upper (s : ℝ) (n : ℕ) (c : Bool) (P : Finset (Point 3 n)) (ω : Ω) :
    observed s n c P ω ≤ 2*(axial s n P 0 ω + axial s n P 1 ω) := by
  cases c
  · change axial s n P 0 ω ≤ _
    linarith only [axial_nn (d := 0) (s := s) (P := P) (ω := ω),
      axial_nn (d := 1) (s := s) (P := P) (ω := ω)]
  rw [mul_add,observed_diag]
  exact skew_upper

theorem unpaid_meas (s : ℝ) (n : ℕ) (c : Bool) (P : Finset (Point 3 n)) :
    Measurable (unpaid s n c P) := by
  let F (σ g : Loc → Loc) : ℝ := (∑ x ∈ dead (restrictBox n σ) P,
    along c (fun d => (g x.val d:ℝ)/Real.sqrt (V n)))^2
  exact measurable_obs s n (fun _ => F)

theorem observed_meas (s : ℝ) (n : ℕ) (c : Bool) (P : Finset (Point 3 n)) :
    Measurable (observed s n c P) := by
  let F (σ g : Loc → Loc) : ℝ := arcSquares (restrictBox n σ) P
    (fun x => along c (fun d => (g x.val d:ℝ)/Real.sqrt (V n)))
  exact measurable_obs s n (fun _ => F)

theorem observed_nn (s : ℝ) (n : ℕ) (c : Bool) (P : Finset (Point 3 n)) (ω : Ω) :
    0 ≤ observed s n c P ω := sum_nonneg fun _ _ => sq_nonneg _

theorem doubled_four {F G H : Ω → ℝ} (h : Measurable F) (p : ∀ ω, 0 ≤ F ω)
    (l : ∀ ω, F ω ≤ 2*(G ω+H ω))
    (a : Integrable (fun ω => G ω ^ 4) (law 3 s))
    (b : Integrable (fun ω => H ω ^ 4) (law 3 s)) :
    Integrable (fun ω => F ω ^ 4) (law 3 s) ∧
    (∫ ω, F ω ^ 4 ∂law 3 s) ≤
      128*((∫ ω, G ω ^ 4 ∂law 3 s)+(∫ ω, H ω ^ 4 ∂law 3 s)) := by
  have t (ω) : F ω ^ 4 ≤ 128*(G ω ^ 4 + H ω ^ 4) := by
    have u := pow_le_pow_left₀ (sq_nonneg _) (sq_split (G ω) (H ω)) 2
    linarith only [pow_le_pow_left₀ (p ω) (l ω) 4,u,sq_nonneg (G ω^2-H ω^2)]
  have k := (a.add b).const_mul 128
  have v : Integrable (fun ω => F ω ^ 4) (law 3 s) := by
    refine k.mono' (h.pow_const 4).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (p ω) _)]
    exact t ω
  refine ⟨v,(integral_mono v k t).trans_eq ?_⟩
  rw [integral_const_mul,integral_add' a b]

end Coarse
end Marks

end PD3
