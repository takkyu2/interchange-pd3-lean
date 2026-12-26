module

public import PD3.CoarseRecover
public import PD3.SamplingLaw
public import PD3.Dense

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

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {P : Finset X}
  {F : Finset X → ℝ} {A W C m p : ℝ} {M : ℕ}

omit [Nonempty X] in
theorem orbit_abs (v : ∀ R, |F R| ≤ A) (P : Finset X) : |orbitMean F P| ≤ A :=
  (abs_mean _ fun σ : Perm X => v (P.image σ)).trans_eq (Law.const ..)

theorem restrict_law (J : Finset I) (F : Finset X → ℝ) :
    (batch I X).E (fun x => orbitMean F (J.image x)) =
    (batch I X).E (fun x => F (J.image x)) := by
  unfold orbitMean
  rw [Law.swap]
  refine Eq.trans (Law.congr _ ?_) (Law.const _ _)
  intro σ
  unfold Law.E
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl I) σ)
  intro x
  simp only [image_image]
  rfl

theorem colliding (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X] :
    (batch I X).prob (fun x => ¬Injective x) ≤ (Fintype.card I:ℝ)^2/vol X := by
  have t := batch_touch I (Equiv.refl X) 0
  simp only [shortage,Nat.cast_zero,zero_add,mul_one_div] at t
  refine (Law.prob_mono _ ?_).trans t
  intro x h
  unfold Injective at h
  push Not at h
  obtain ⟨i,j,a,b⟩ := h
  exact ⟨i,j,b,0,le_rfl,a⟩

theorem prefix_price (a : 0 ≤ A) (v : ∀ R, |F R| ≤ A) {J : Finset I} (h : J.card = P.card) :
    (batch I X).E (fun x => F (J.image x)) ≤
    orbitMean F P + 2*A*((Fintype.card I:ℝ)^2/vol X) := by
  rw [← restrict_law]
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (colliding I X) (by positivity)))
  rw [Law.prob,← Law.const_mul,← Law.const (batch I X) (orbitMean F P),← Law.add]
  apply Law.mono
  intro x
  by_cases e : Injective x
  · rw [orbit_eq F ((card_image_of_injective J e).trans h),ind_false (not_not.mpr e)]
    simp
  rw [ind_true e,mul_one]
  linarith only [abs_le.mp (orbit_abs v P),abs_le.mp (orbit_abs v (J.image x))]

theorem price_lift (a : 0 ≤ A) (v : ∀ R, |F R| ≤ A) (b : 0 ≤ m)
    (w : 4*m ≤ M) (p₀ : 0 ≤ p) (p₁ : p ≤ 1) (d : vol X*p = m)
    (h : ∀ J : Finset (Fin M), (J.card:ℝ) ≤ 4*m →
      C ≤ (batch (Fin M) X).E (fun x => F (J.image x)) + W) :
    C ≤ (chooseSet X p).E F + W + 2*A*(M^2/vol X) + 2*A*Real.exp (-(4*m)/2) := by
  have t (P : Finset X) :
      C ≤ orbitMean F P + W + 2*A*(M^2/vol X) + 2*A*ind (4*m < (P.card:ℝ)) := by
    have z : 0 ≤ 2*A*(M^2/vol X) := by have := vol_pos X; positivity
    by_cases r : 4*m < (P.card:ℝ)
    · rw [ind_true r,mul_one]
      have i := h ∅ (by simp; linarith)
      have j : (batch (Fin M) X).E (fun x => F (image x ∅)) ≤ A :=
        (Law.mono _ fun x => (le_abs_self _).trans (v (image x ∅))).trans_eq (Law.const ..)
      linarith only [i,j,z,abs_le.mp (orbit_abs v P)]
    have k : P.card ≤ (univ : Finset (Fin M)).card := by
      rw [card_univ,Fintype.card_fin]
      exact_mod_cast (not_lt.mp r).trans w
    obtain ⟨J,_,y⟩ := exists_subset_card_eq k
    rw [ind_false r,mul_zero]
    have e := prefix_price a v y
    rw [Fintype.card_fin] at e
    linarith only [e,h J (by rw [y];exact not_lt.mp r)]
  have u : (chooseSet X p).E (orbitMean F) = (chooseSet X p).E F := by
    unfold orbitMean
    rw [Law.swap]
    simp only [bern_orbit,Law.const]
  refine le_trans ((Law.const (chooseSet X p) C).symm.le.trans (Law.mono _ t)) ?_
  rw [Law.add,Law.add,Law.add,u,Law.const,Law.const,Law.const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Gap.Fine.crowded p₀ p₁ (by rw [d])) (by positivity))

end Coarse
end Marks

end PD3
