module

public import PD3.BandVariance

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Wind
variable {X : Type} [Fintype X] [DecidableEq X] {σ : Equiv.Perm X}
  {p t c : ℝ} {C D P W : Finset X} {f : Finset X → ℝ}

open Real
variable {τ : X → Equiv.Perm X} {a : ℝ}

theorem hit_count (v : ∀ x, Injective (fun y => τ y x)) (W C : Finset X) :
    ∑ y, ind (¬Disjoint C (W.image (τ y))) ≤ (W.card:ℝ) * C.card := by
  have u (y : X) := each_hit (W.image (τ y)) C
  simp only [sum_image (Equiv.injective _).injOn] at u
  refine (sum_le_sum (s := univ) (fun y _ => u y)).trans ?_
  rw [sum_comm]
  have t (x : X) : ∑ y, ind (τ y x ∈ C) ≤ (C.card:ℝ) := by
    rw [← sum_ind C,← Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (v x)))
      (fun z => ind (z ∈ C))]
    exact le_rfl
  exact (sum_le_sum (s := W) (fun x _ => t x)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

theorem void_budget (h : p ∈ Set.Icc 0 1) (r : 0 ≤ c)
    (j : 4*a^2*(1+c) ≤ p*vol X) (u : a^2 ≤ vol X) (C : Finset X) :
    2*a * (a*C.card) * voidProb p C ≤
      (vol X/2) * (voidProb p C * (1-voidProb p C)) + (2*(vol X)^2)*exp (-c) := by
  have i : 0 ≤ voidProb p C := pow_nonneg (sub_nonneg.mpr h.2) C.card
  have l : voidProb p C ≤ 1 := pow_le_one₀ (sub_nonneg.mpr h.2) (by linarith [h.1])
  have e : voidProb p C ≤ exp (-(C.card:ℝ)*p) := by
    rw [voidProb,← choose_void h.1 h.2]
    exact Fine.missed h.1 h.2 C

  have s₀ := mul_nonneg i (sub_nonneg.mpr l)
  by_cases d : c ≤ (C.card:ℝ)*p
  · have m : (C.card:ℝ) ≤ vol X := Nat.cast_le.mpr (card_le_univ _)
    refine le_add_of_nonneg_of_le (mul_nonneg (by unfold vol; positivity) s₀) ?_
    rw [show 2*a*(a*C.card) = 2*(a^2*C.card) by ring, _root_.sq (vol X)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul u m (Nat.cast_nonneg _)
      (by unfold vol; positivity)) (by norm_num)) (e.trans ?_) i (by unfold vol; positivity)
    rw [neg_mul,exp_le_exp,neg_le_neg_iff]
    exact d
  apply le_add_of_le_of_nonneg _ (by positivity)
  have m : ((C.card:ℝ)*p + 1) * voidProb p C ≤ 1 := by
    refine (mul_le_mul (add_one_le_exp _) e i (exp_pos _).le).trans_eq ?_
    rw [← exp_add,neg_mul,add_neg_cancel,exp_zero]
  have f := (mul_le_mul_of_nonneg_right j (Nat.cast_nonneg (α := ℝ) C.card))
  have g : (4*a^2*C.card:ℝ) ≤ vol X * (1-voidProb p C) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+c by linarith)
    have k : (C.card:ℝ)*p ≤ (1+c)*(1-voidProb p C) := by
      have t := mul_le_mul_of_nonneg_right (not_le.mp d).le (sub_nonneg.mpr l)
      nlinarith only [t,m]
    have h' := mul_le_mul_of_nonneg_left k (show 0 ≤ vol X by unfold vol; positivity)
    linarith only [f,h']
  linarith only [mul_le_mul_of_nonneg_right g i]


theorem total_debit (h : p ∈ Set.Icc 0 1) (v : ∀ x, Injective (fun y => τ y x))
    (r : 0 ≤ c) (j : 4*(W.card:ℝ)^2*(1+c) ≤ p*vol X) (u : (W.card:ℝ)^2 ≤ vol X)
    (σ : Equiv.Perm X) (f : Finset X → ℝ) :
    (∑ y, 2 * (W.card:ℝ) * ∑ C ∈ internal σ ∅,
        ind (¬Disjoint C (W.image (τ y))) * (voidProb p C * (f C)^2)) ≤
      vol X/2 * moment σ p f +
      2*(vol X)^2*exp (-c) * ∑ C ∈ internal σ ∅, (f C)^2 := by
  rw [moment_formula _ h,← mul_sum,sum_comm]
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sq_nonneg _)) (by unfold vol; positivity)) _)
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro C _
  have b : 0 ≤ voidProb p C := pow_nonneg (sub_nonneg.mpr h.2) C.card
  rw [← sum_mul,← mul_assoc (2*(W.card:ℝ)),← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right
    (le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hit_count v W C) (by positivity)) b)
      (void_budget h r j u C)) (sq_nonneg _)) ?_
  exact le_of_eq (by ring)



theorem shift_compare (h : p ∈ Set.Icc 0 1) (v : ∀ x, Injective (fun y => τ y x))
    (r : 0 ≤ c) (j : 4*(W.card:ℝ)^2*(1+c) ≤ p*vol X) (u : (W.card:ℝ)^2 ≤ vol X)
    (σ : Equiv.Perm X) (g : X → ℝ) :
    vol X * ((chooseSet X p).E fun P => (∑ x ∈ dead σ P, g x)^2) ≤
      4 * (∑ y, (chooseSet X p).E fun P =>
        (∑ x ∈ dead σ (W.image (τ y) ∪ P), g x)^2) +
      4*(vol X)^2*exp (-c)*(∑ C ∈ internal σ ∅, (∑ x ∈ C, g x)^2) := by
  let f (C : Finset X) := ∑ x ∈ C, g x
  have a := sum_le_sum (s := univ) fun y _ => one_shift σ h (W.image (τ y)) f
  simp only [sum_const,nsmul_eq_mul,card_univ,sum_add_distrib,
    card_image_of_injective W (Equiv.injective _)] at a
  rw [← mul_sum] at a
  have b := total_debit h v r j u σ f
  simp_rw [voidRead]
  change vol X * moment σ p f ≤ 4 * (∑ y, (chooseSet X p).E fun P =>
      (voidSum σ f (W.image (τ y) ∪ P))^2) +
      4*(vol X)^2*exp (-c)*(∑ C ∈ internal σ ∅, (f C)^2)
  change vol X * moment σ p f ≤ _ at a
  linarith only [a,b]


end CurrentBand
end Gap

end PD3
