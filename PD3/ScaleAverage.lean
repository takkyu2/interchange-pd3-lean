module

public import PD3.Convolution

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

theorem weighted_sq {α : Type} (S : Finset α) (w f : α → ℝ)
    (n : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * f i)^2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i * f i ^ 2 := by
  let u := fun i => Real.sqrt (w i)
  have a (i) (e : i ∈ S) : (u i)^2 = w i := Real.sq_sqrt (n _ e)
  have k := sum_mul_sq_le_sq_mul_sq S u (fun i => u i * f i)
  simp only [← mul_assoc,← _root_.sq,mul_pow] at k
  have d (g : α → ℝ) :
      (∑ i ∈ S, u i ^ 2 * g i) = ∑ i ∈ S, w i * g i :=
    sum_congr rfl fun i e => by rw [a i e]
  rw [d _,sum_congr rfl a,d _] at k
  exact k

theorem part_shift {e u : ℝ} (d : 0 ≤ e)
    (h : |u| ≤ 3*((k:ℝ)*Real.sqrt (e / (box r).card))) :
    ((box r).card:ℝ)*u^2 ≤ 9*(k:ℝ)^2*e := by
  have w : 0 < ((box r).card:ℝ) := by exact_mod_cast card_pos.mpr (box_has r)
  have t := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at t
  exact (mul_le_mul_of_nonneg_left t w.le).trans_eq (by field_simp; ring)

theorem one_level (f : X → ℝ) (u : Coord 3) (p : 2*(R-1) < N) (e : k < R) :
    ((box k).card:ℝ) * (smooth C f k u - smooth C f (R-1) u)^2 ≤
      36*(R:ℝ)^2 * charge G ∅ f (C.proj u) (2*R) := by
  let E := charge G ∅ f (C.proj u) (2*R)
  have d : 0 ≤ E := charge_nonneg ..
  have a := shift_avg C f (show 2*k < N by omega) (show R-1+k ≤ 2*R by omega) u
  have b := shift_avg C f p (show k+(R-1) ≤ 2*R by omega) u
  rw [Moving.commute C f (R-1)] at b
  have c : ((box k).card:ℝ) ≤ (box (R-1)).card := by
    rw [box_card,box_card]
    exact_mod_cast Nat.pow_le_pow_left (by omega) 3
  have x := part_shift d a
  have y := (mul_le_mul_of_nonneg_right c (sq_nonneg _)).trans (part_shift d b)
  have z : ∀ j : ℕ, j ≤ R → 9*(j:ℝ)^2*E ≤ 9*(R:ℝ)^2*E := by
    intro j w
    gcongr
  have m := x.trans (z _ (by omega))
  have l := y.trans (z _ e.le)
  have w := mul_nonneg (Nat.cast_nonneg (α := ℝ) (box k).card)
    (sq_nonneg (smooth C f k u + smooth C f (R-1) u - 2*twice C f k (R-1) u))
  unfold E at *
  linarith only [m,l,w]


theorem mass_eq (r : ℕ) : (∑ k ∈ range r, ((box k).card:ℝ)) = mass r := by
  simp [mass,box_card]

theorem sum_eq (f : X → ℝ) (u : Coord 3) (p : 2*(r-1) < N) (b : 0 < r) (z : ℝ) :
    mass r * (convolve G f r (C.proj u) - z) =
      ∑ k ∈ range r, ((box k).card:ℝ) * (smooth C f k u - z) := by
  rw [lift_sum C _ _ p,mul_sub,mul_div_cancel₀ _ (mass_pos b).ne']
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mass_eq]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  unfold smooth Grid.avg
  rw [mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr (box_has k)).ne')]

theorem compare (f : X → ℝ) (u : Coord 3) (p : 2*(R-1) < N) (b : 0 < r)
    (e : r ≤ R) (q : R ≤ 2*r) :
    (r:ℝ) * (convolve G f r (C.proj u) - smooth C f (R-1) u)^2 ≤
      144 * charge G ∅ f (C.proj u) (2*R) := by
  let z := smooth C f (R-1) u
  let E := charge G ∅ f (C.proj u) (2*R)
  have a := mass_pos b
  have l : 0 ≤ E := charge_nonneg ..
  have m := weighted_sq (range r) (fun k => ((box k).card:ℝ))
    (fun k => smooth C f k u - z) (fun _ _ => by positivity)
  rw [← sum_eq C _ _ (by omega) b,mass_eq,mul_pow,pow_two (mass r),mul_assoc] at m
  have d := le_of_mul_le_mul_left m a
  have h : mass r * (convolve G f r (C.proj u) - z)^2 ≤
      r * (36*(R:ℝ)^2 * E) := by
    exact d.trans ((sum_le_card_nsmul _ _ _ fun k hk =>
      one_level C f u p (lt_of_lt_of_le (mem_range.mp hk) e)).trans_eq
        (by rw [card_range,nsmul_eq_mul]))
  apply le_of_mul_le_mul_left _ a
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) r)).trans ?_
  have w := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) R)
    (show (R:ℝ) ≤ 2*r by exact_mod_cast q) 2
  have t := mul_le_mul_of_nonneg_right (mass_lower b) l
  change _ ≤ mass r * (144 * E)
  linarith only [t,mul_le_mul_of_nonneg_right w (show 0 ≤ (r:ℝ)^2*E by positivity)]


end Tent
end Gap

end PD3
