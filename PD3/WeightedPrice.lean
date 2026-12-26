module

public import PD3.WeightedDual

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Tent
open Conduct Moving
variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N J j i h t k r R : ℕ} (C : Chart 3 N G)
  {f F U : X → ℝ} {E : Bond X → ℝ} {A a b : ℝ}

theorem price_power (i : ℕ) (v : 0 ≤ a) :
    (i+1:ℝ)^2 * (a/((2^i:ℕ):ℝ)^3) ≤ a/(2:ℝ)^i := by
  have b : (i:ℝ)+1 ≤ (2:ℝ)^i := by exact_mod_cast (Nat.lt_two_pow_self (n := i))
  push_cast
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b 2)
    (by positivity : 0 ≤ a/((2:ℝ)^i)^3)).trans_eq ?_
  field_simp

theorem power_tail (n h : ℕ) (v : 0 ≤ a) :
    ∑ i ∈ Ico h n, a/(2:ℝ)^i ≤ 2*a/(2:ℝ)^h := by
  rcases le_total h n with l|l
  · let P := fun i : ℕ => 2*a/(2:ℝ)^i
    have e (i : ℕ) : a/(2:ℝ)^i = P i - P (i+1) := by
      unfold P
      rw [pow_succ]
      field_simp
      ring
    simp_rw [e,telescoping P l]
    exact sub_le_self _ (by unfold P; positivity)
  rw [Ico_eq_empty_of_le l,sum_empty]
  positivity

def tailPrice (G : Ground X) (F U : X → ℝ) (A : ℝ) (k h J : ℕ) :=
  A * (∑ i ∈ Ico h (J+1), (i+1:ℝ)^(k+2) * band G F (2^i)) +
    2*highCost F U/(2:ℝ)^h

include C in
omit [DecidableEq X] in
theorem weighted_cost (F U : X → ℝ) (A : ℝ) (k h : ℕ) (b : RangeEnd N J) :
    weightedBands G F U A k h J ≤ tailPrice G F U A k h J := by
  unfold weightedBands tailPrice
  apply le_trans _ (add_le_add le_rfl (power_tail (J+1) h (high_nonneg F U)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have z := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (mem_Ico.mp hi).2)
  have l : 2*(2^i-1) < N := by have := b.small; omega
  apply (mul_le_mul_of_nonneg_left (local_band_cost C F U A k l) (sq_nonneg _)).trans
  rw [mul_add,pow_add]
  exact add_le_add (by apply le_of_eq; ring) (price_power i (high_nonneg F U))

include C in
theorem tail_bound (w : weightedEnergy G f U E A k) (u : ∀ e ∈ G.edges, 0 ≤ E e)
    (p : 0 ≤ A) (b : RangeEnd N J) (F : X → ℝ) (o : X) (m : Moving.Top N t) (l : h ≤ J) :
    pairing G F (fun x => f x - level C f t o) (2^h) ^ 2 ≤
      11000000000 * tailPrice G F U A k h J * (∑ e ∈ G.edges, E e) :=
  (weighted_dual C w u p b F o m l).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weighted_cost C F U A k h b)
      (by norm_num)) (sum_nonneg u))

include C in
theorem centered_bound (w : weightedEnergy G f U E A k) (u : ∀ e ∈ G.edges, 0 ≤ E e)
    (p : 0 ≤ A) (b : RangeEnd N J) (F : X → ℝ) (o : X) (m : Moving.Top N t) :
    ((∑ x, F x * f x) - (∑ x, F x) * level C f t o)^2 ≤
      11000000000 * tailPrice G F U A k 0 J * (∑ e ∈ G.edges, E e) := by
  have z := tail_bound C w u p b F o m (Nat.zero_le _)
  simpa only [pow_zero,pairing,kernel_one C ((Nat.zero_le _).trans_lt m.1),
    mul_sub,sum_sub_distrib,← sum_mul] using z


def truncated (G : Ground X) (F f : X → ℝ) (r : ℕ) :=
  ∑ x, F x * (f x - convolve G (convolve G f r) r x)

include C in
omit [DecidableEq X] in
theorem shift_convolve (v : 0 < r) (l : 2*(r-1) < N) (f : X → ℝ) (c : ℝ) (x : X) :
    convolve G (fun y => f y - c) r x = convolve G f r x - c := by
  simp only [convolve,mul_sub,sum_sub_distrib,← sum_mul,peak_mass C x l,sub_div,
    mul_div_cancel_left₀ _ (mass_pos v).ne']

include C in
omit [DecidableEq X] in
theorem truncated_error (v : 0 < r) (l : 2*(r-1) < N) (F f : X → ℝ) (c : ℝ) :
    (∑ x, F x*f x) - (∑ x, F x)*c - truncated G F f r =
      pairing G F (fun x => f x-c) r := by
  unfold pairing
  rw [pair C]
  have h : convolve G (fun x => f x-c) r = fun x => convolve G f r x - c :=
    funext (shift_convolve C v l f c)
  simp only [h,shift_convolve C v l,truncated,mul_sub,sum_sub_distrib,← sum_mul]
  ring

include C in
theorem truncate_price (w : weightedEnergy G f U E A k) (u : ∀ e ∈ G.edges, 0 ≤ E e)
    (p : 0 ≤ A) (b : RangeEnd N J) (F : X → ℝ) (o : X) (m : Moving.Top N t) (l : h ≤ J) :
    ((∑ x, F x*f x) - (∑ x, F x)*level C f t o - truncated G F f (2^h))^2 ≤
      11000000000 * tailPrice G F U A k h J * (∑ e ∈ G.edges, E e) := by
  have v := Nat.pow_le_pow_right (by decide : 0 < 2) l
  rw [truncated_error C (by positivity) (by have := b.small; omega)]
  exact tail_bound C w u p b _ _ m l


end Tent
end Gap

end PD3
