module

public import PD3.ScaleEnergy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Tent

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N J j k r R : ℕ} (C : Chart 3 N G)

open Moving

variable (F f : X → ℝ)

def band (G : Ground X) (F : X → ℝ) (r : ℕ) :=
  ∑ x, (∑ y, F y * weight G r x y)^2

def modes (G : Ground X) (F : X → ℝ) (J : ℕ) :=
  ∑ i ∈ range (J+1), band G F (2^i)

def pairing (G : Ground X) (F f : X → ℝ) (r : ℕ) :=
  ∑ x, convolve G F r x * convolve G f r x

omit [DecidableEq X] in
theorem band_nonneg (G : Ground X) (r : ℕ) : 0 ≤ band G F r :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq X] in
theorem modes_nonneg (G : Ground X) (J : ℕ) : 0 ≤ modes G F J :=
  sum_nonneg fun _ _ => band_nonneg ..

omit [DecidableEq X] in
theorem band_eq (G : Ground X) (r : ℕ) :
    band G F r = (r:ℝ)^2 * (∑ x, convolve G F r x ^ 2) := by
  rw [band,mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [← mul_pow,← weight_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq X] in
theorem band_le (G : Ground X) (k : j ≤ J) :
    (↑(2^j:ℕ):ℝ)^2 * (∑ x, convolve G F (2^j) x ^ 2) ≤ modes G F J := by
  rw [← band_eq]
  exact single_le_sum (s := range (J+1)) (f := fun i => band G F (2^i))
    (fun _ _ => band_nonneg ..) (mem_range.mpr (by omega))

include C in
theorem pair_sub (p : 2*(r-1) < N) (q : 2*(R-1) < N) :
    pairing G F f r - pairing G F f R =
      ∑ x, (convolve G F r x + convolve G F R x) *
        (convolve G f r x - convolve G f R x) := by
  have k : (∑ x, convolve G F r x * convolve G f R x) =
      ∑ x, convolve G F R x * convolve G f r x := by
    rw [pair C,pair C]
    exact sum_congr rfl fun x _ => by rw [Tent.commute C f x q p]
  simp only [pairing,add_mul,mul_sub,sum_sub_distrib,sum_add_distrib]
  linarith only [k]

omit [DecidableEq X] in
theorem adjacent (G : Ground X) (d : j < J) :
    let r := (2:ℕ)^j
    (r:ℝ)^2 * (∑ x, (convolve G F r x + convolve G F (2*r) x)^2) ≤ 4*modes G F J := by
  let r := (2:ℕ)^j
  let A := convolve G F r
  let B := convolve G F (2*r)
  have e : (∑ x, (A x+B x)^2) ≤ 2*(∑ x, A x^2) + 2*(∑ x, B x^2) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun x _ => by linarith only [sq_nonneg (A x - B x)]
  refine (mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ r^2)).trans ?_
  have k : (r:ℝ)^2 * (∑ x, A x^2) ≤ modes G F J := band_le F G d.le
  have y := band_le F G d
  rw [pow_succ' (2:ℕ) j] at y
  have h : (r:ℝ)^2 * (∑ x, B x^2) ≤ modes G F J :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show (r:ℝ) ≤ (↑(2*r:ℕ):ℝ) by exact_mod_cast (show r ≤ 2*r by omega)) 2)
      (sum_nonneg fun _ _ => sq_nonneg _)).trans y
  linarith only [k,h]


include C in
theorem pair_step (d : j < J) (n : 2*(2^J-1) < N) :
    (pairing G F f (2^j) - pairing G F f (2^(j+1)))^2 ≤
      1679616 * modes G F J * G.energy ∅ f := by
  let r := (2:ℕ)^j
  have a : 0 < r := by unfold r; positivity
  have b : 2*(2*r-1) < N := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show j+1 ≤ J from d)
    rw [pow_succ' (2:ℕ)] at h
    unfold r
    omega
  rw [pow_succ' (2:ℕ),pair_sub C F f (by change 2*(r-1) < N; omega) b]
  refine (sum_mul_sq_le_sq_mul_sq ..).trans ?_
  have v := scale_energy C f a b
  refine (mul_le_mul_of_nonneg_left v (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  have u := mul_le_mul_of_nonneg_right (adjacent F G d) (G.nonneg ∅ f)
  unfold r
  linarith only [u]

include C in
theorem bulk (n : 2*(2^J-1) < N) :
    ((∑ x, F x * f x) - pairing G F f (2^J))^2 ≤
      J^2 * (1679616 * modes G F J * G.energy ∅ f) := by
  let g (i : ℕ) := pairing G F f (2^i)
  have p : g 0 = ∑ x, F x * f x := by
    simp [g,pairing,kernel_one C ((Nat.zero_le _).trans_lt n)]
  rw [← p,show pairing G F f (2^J) = g J from rfl,
    ← sum_range_sub' g J]
  have h := sum_mul_sq_le_sq_mul_sq (range J) (fun _ => (1:ℝ)) (fun i => g i - g (i+1))
  simp only [one_pow,one_mul,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  refine h.trans ?_
  rw [pow_two (J:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sum_le_card_nsmul _ _ _ fun i e => pair_step C F f (mem_range.mp e) n).trans_eq
    (by rw [card_range,nsmul_eq_mul])


end Tent
end Gap

end PD3
