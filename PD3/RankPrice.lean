module

public import PD3.RankSwap

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks Gap Gap.Wind Pulse VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {s u η : ℝ} {n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}

theorem axis_int (I : Type) [Fintype I] [DecidableEq I] (hs : 0 < s) (n r : ℕ) :
    Integrable (xRead s n r (vecEnergy I)) (law 3 s) ∧
    Integrable (xRead s n r (vecPeak I)) (law 3 s) ∧
    Integrable (xRead s n r (vecTotal I)) (law 3 s) :=
  ⟨(allAxes_integral hs (f := fun (S : Finset I) y => Z S y)
      (squareAt_int I hs n r)).1,
   (allAxes_integral hs (f := fun (_ : Finset I) y => highEntry y)
      (high_int I hs n r)).1,
   (allAxes_integral hs (f := fun (S : Finset I) y => T S y ^ 2)
      (totalAt_int I hs n r)).1⟩

def mixedError (s : ℝ) (n r m : ℕ) (ζ : Fin k → R3) (x : (Fin k → ℝ) → ℝ) :=
  ∫ ω, redraw s n r (residual (I := Fin m) ζ x) ω ∂law 3 s

theorem mixed_eq (s : ℝ) (n r m : ℕ) (ζ : Fin k → R3) (x : (Fin k → ℝ) → ℝ) :
    mixedError s n r m ζ x =
    avg s n r (residual (I := Fin m) ζ x) +
      ∫ ω, vectorGap s n r (residual (I := Fin m) ζ x) ω ∂law 3 s :=
  integral_add (xRead_int (residual_small ζ x) s n r) (vectorGap_int (residual_small ζ x) s n r)

theorem mixed_price (hs : 0 < s) (n r m : ℕ) (ζ : Fin k → R3) (x : (Fin k → ℝ) → ℝ)
    (h : 1 ≤ u) :
    |mixedError s n r m ζ x| ≤
      Stein.fee (Fin k) 1 * (1/u) * (1+radius ζ ^ 2 * avg s n r (vecEnergy (Fin m))) +
      (2 * u^2 * radius ζ^2) * (avg s n r (vecPeak (Fin m)) + avg s n r (vecTotal (Fin m))) +
      2 * ∫ ω, few (Fin m) s n r u ω ∂law 3 s := by
  obtain ⟨a,b,c⟩ := axis_int (Fin m) hs n r
  have d : Integrable (redraw s n r (residual (I := Fin m) ζ x)) (law 3 s) :=
    (xRead_int (residual_small ζ x) s n r).add (vectorGap_int (residual_small ζ x) s n r)
  let g := Stein.fee (Fin k) 1 * (1/u)
  let l := 2*u^2*radius ζ^2
  have i := ((integrable_const (1:ℝ)).add (a.const_mul (radius ζ^2))).const_mul g
  have j := (b.add c).const_mul l
  have e := (few_int (Fin m) s n r u).const_mul 2
  refine (abs_integral_le_integral_abs ..).trans ((integral_mono d.abs ((i.add j).add e)
    (redraw_price s n r ζ x h)).trans_eq ?_)
  refine (integral_add (i.add j) e).trans ?_
  refine (congrArg (· + _) (integral_add i j)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,
    integral_add (integrable_const _) (a.const_mul _),integral_const_mul,integral_const_mul,
    integral_add b c,integral_const_mul,integral_const,probReal_univ,one_smul]
  rfl


theorem varying_price {f : ℕ → ℕ → ℝ} {L : ℕ → ℝ} (b : Polylog L)
    (h : ∀ g : ℕ → ℝ, Polylog g → (∀ n, 1 ≤ g n) →
      ∃ v, BatchSmall v ∧ ∀ᶠ q in atTop, ∀ᶠ n in atTop,
        |f q n| ≤ L n / g n + v q n) :
    BatchSmall f := by
  suffices t : BatchSmall (fun q n => |f q n|) from t.mono
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => le_rfl)
  refine BatchSmall.of_nn (fun _ _ => abs_nonneg _) ?_
  intro w l p
  let g (n : ℕ) := cutAt n (w n * L n) ^ 2
  have j : ∀ n, 1 ≤ g n := fun _ =>
    one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  obtain ⟨v,e,z⟩ := h g ((cutAt_slow (l.mul b)).pow 2) j
  filter_upwards [e w l,z] with q a y
  have c := (logSide_top.const_div_atTop 1).add a
  rw [zero_add] at c
  refine ⟨_,c,?_⟩
  filter_upwards [y,logSide_top.eventually (eventually_gt_atTop 0)] with n t r
  refine (mul_le_mul_of_nonneg_left t (p n)).trans ?_
  rw [mul_add,← mul_div_assoc]
  exact add_le_add (le_trans (div_le_div_of_nonneg_right (le_abs_self _) (zero_le_one.trans (j n)))
    (cutAt_price r)) le_rfl


end Blocks

end PD3
