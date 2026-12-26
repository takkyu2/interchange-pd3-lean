module

public import PD3.Excursion

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Dyadic
open Gap Gap.Wind Pin TraceArc MarkedCurrent
set_option synthInstance.maxSize 512
variable {s c e : ℝ} {n a M i j t : ℕ} {ω : Ω} {x y : Point 3 n}

def bitCharge (σ : State n) (x : Point 3 n) (i : ℕ) :=
  coded x (2^i) σ / (2:ℝ)^i

def arcWeight (σ : State n) (x : Point 3 n) (i : ℕ) := normalizer n * bitCharge σ x i

def amount (σ : State n) := ∑ x, ∑ i ∈ range (scales n), arcWeight σ x i

def closeAmount (a M : ℕ) (σ : State n) := coupled σ (arcWeight σ) (scales n) a M

def readTotal (σ : State n) := 4 * scales n * amount σ / V n

def readClose (a M : ℕ) (σ : State n) :=
  (4 * (scales n:ℝ))^2 * closeAmount a M σ / (V n)^2

def readBound (n : ℕ) := 4 * (scales n:ℝ)^2 * normalizer n

theorem bit_nonneg (σ : State n) (x : Point 3 n) (i : ℕ) : 0 ≤ bitCharge σ x i :=
  div_nonneg (coded_nn ..) (by positivity)

theorem bit_small (h : i ∈ range (scales n)) (σ : State n) (x : Point 3 n) :
    bitCharge σ x i ≤ 1 := by
  rw [bitCharge,div_le_iff₀ (by positivity),one_mul]
  exact (coded_unit x (leg_fits (mem_range.mp h)) σ).2.trans (one_le_pow₀ (by norm_num))

theorem weight_nn (σ : State n) (x : Point 3 n) (i : ℕ) : 0 ≤ arcWeight σ x i :=
  mul_nonneg (sq_nonneg _) (bit_nonneg ..)

theorem readClose_nn (a M : ℕ) (σ : State n) : 0 ≤ readClose a M σ :=
  div_nonneg (mul_nonneg (sq_nonneg _) (coupled_nn (weight_nn σ))) (sq_nonneg _)

theorem readTotal_bounds (σ : State n) : readTotal σ ∈ Set.Icc 0 (readBound n) := by
  have v := V_pos n
  refine ⟨div_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => weight_nn ..)) v.le,?_⟩
  have a : amount σ ≤ ∑ _ : Point 3 n, ∑ _ ∈ range (scales n), normalizer n :=
    sum_le_sum fun x _ => sum_le_sum fun i h =>
      mul_le_of_le_one_right (sq_nonneg _) (bit_small h σ x)
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 4 * scales n)) v.le).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,show (Fintype.card (Point 3 n):ℝ) = V n from vol_eq n,
    sum_const,card_range,nsmul_eq_mul,readBound]
  field_simp

theorem weight_true (z : peak s n 0 ω ≤ rangeStep n) (x : Point 3 n) (i : ℕ) :
    arcWeight (physical s n ω) x i = chargeAt s n ω i x.val := by
  rw [arcWeight,bitCharge,←mul_div_assoc,code_actual z]
  rfl

theorem readTotal_true (z : peak s n 0 ω ≤ rangeStep n) :
    readTotal (physical s n ω) = total s n ω := by
  simp only [readTotal,amount,weight_true z,total,price,←mul_sum]
  rw [Finset.sum_coe_sort (sites 3 n) (fun x => ∑ i ∈ range (scales n), chargeAt s n ω i x)]

def twoBits (x y : Point 3 n) (i j : ℕ) (σ : State n) :=
  bitCharge σ x i * bitCharge σ y j

theorem pair_bits (x y : Point 3 n) (i j : ℕ) :
    PairTest x y (2^i) (2^j) (twoBits x y i j) := by
  intro α β h g
  simp only [twoBits,bitCharge,coded_initial x _ α β h,coded_initial y _ α β g]

theorem pair_unit (u : i ∈ range (scales n)) (v : j ∈ range (scales n)) (σ : State n) :
    twoBits x y i j σ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (bit_nonneg ..) (bit_nonneg ..),(mul_le_of_le_one_right
    (bit_nonneg ..) (bit_small v σ y)).trans (bit_small u σ x)⟩

end Dyadic

namespace Dyadic
open Gap Gap.Wind Pin TraceArc MarkedCurrent
set_option synthInstance.maxSize 512
variable {s c e : ℝ} {n a M i j t : ℕ} {ω : Ω} {x y : Point 3 n}

theorem couple_mean (h : LinkTest s n a M c e) (x y : Point 3 n)
    (u : i ∈ range (scales n)) (v : j ∈ range (scales n)) :
    (spatialLaw s n).E (fun σ => couple σ (arcWeight σ) a M x i y j) ≤
      (spatialLaw s n).E (fun σ =>
        4 * (c * (arcWeight σ x i * arcWeight σ y j) + normalizer n ^ 2 * e)) := by
  have z := h x y (2^i) (2^j) (twoBits x y i j) (by positivity) (by positivity)
    (pair_bits x y i j) (pair_unit u v)
  have q (σ : State n) :
      arcWeight σ x i * arcWeight σ y j = normalizer n ^ 2 * twoBits x y i j σ := by
    unfold arcWeight twoBits
    ring
  simp only [couple,q,mul_assoc,Law.const_mul,Law.add,Law.const]
  unfold linkWeight at z
  linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg (normalizer n))]

theorem pair_sum (σ : State n) (c b : ℝ) :
    ∑ x, ∑ i ∈ range (scales n), ∑ y, ∑ j ∈ range (scales n),
      4 * (c * (arcWeight σ x i * arcWeight σ y j) + b) =
        4 * (c * amount σ ^ 2 + (V n * scales n)^2 * b) := by
  simp only [← mul_sum,sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,card_range,card_univ,
    show (Fintype.card (Point 3 n):ℝ) = V n from vol_eq n,amount]
  ring

theorem close_mean (h : LinkTest s n a M c e) :
    (spatialLaw s n).E (closeAmount a M) ≤
      4 * (c * (spatialLaw s n).E (fun σ => amount σ ^ 2) +
        (V n * scales n)^2 * (normalizer n ^ 2 * e)) := by
  have b : (spatialLaw s n).E (closeAmount a M) ≤ (spatialLaw s n).E (fun σ =>
      ∑ x, ∑ i ∈ range (scales n), ∑ y, ∑ j ∈ range (scales n),
        4 * (c * (arcWeight σ x i * arcWeight σ y j) + normalizer n ^ 2 * e)) := by
    unfold closeAmount coupled
    simp only [Law.sum]
    exact sum_le_sum fun x _ => sum_le_sum fun i u => sum_le_sum fun y _ =>
      sum_le_sum fun j v => couple_mean h x y u v
  simpa only [pair_sum,Law.const_mul,Law.add,Law.const] using b

theorem close_bound (h : LinkTest s n a M c e) :
    (spatialLaw s n).E (readClose a M) ≤
      4 * (c * (spatialLaw s n).E (fun σ => readTotal σ ^ 2) + readBound n ^ 2 * e) := by
  unfold readClose
  simp only [readTotal,div_pow,mul_pow]
  simp only [div_eq_mul_inv,Law.const_mul,Law.mul_const]
  rw [readBound]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (close_mean h) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (inv_nonneg.mpr (sq_nonneg _))).trans_eq ?_
  have hn := V_pos n
  field_simp

end Dyadic

end PD3
