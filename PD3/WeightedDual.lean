module

public import PD3.WeightedTop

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

omit [Fintype X] in
theorem weightedEnergy.center (h : weightedEnergy G f U E A k) (z : ℝ) :
    weightedEnergy G (fun x => f x-z) U E A k :=
  fun i e m => by simpa [Bond.cost] using h i e m

def weightedBands (G : Ground X) (F U : X → ℝ) (A : ℝ) (k h J : ℕ) :=
  ∑ i ∈ Ico h (J+1), (i+1:ℝ)^2 * localBand G F U A k i

include C in
theorem weighted_dual (w : weightedEnergy G f U E A k) (u : ∀ e ∈ G.edges, 0 ≤ E e)
    (p : 0 ≤ A) (b : RangeEnd N J) (F : X → ℝ) (o : X) (m : Moving.Top N t) (l : h ≤ J) :
    pairing G F (fun x => f x - level C f t o) (2^h) ^ 2 ≤
      11000000000 * weightedBands G F U A k h J * (∑ e ∈ G.edges, E e) := by
  let g := fun x => f x - level C f t o
  let P := fun i : ℕ => pairing G F g (2^i)
  let D := ∑ e ∈ G.edges, E e
  let Z := weightedBands G F U A k h J
  let a := localBand G F U A k
  have v : 0 ≤ D := sum_nonneg u
  have z (i : ℕ) : 0 ≤ a i := localBand_nn p _ _ _ _ _
  have y (i : ℕ) (r : i ∈ Ico h J) :
      (P i-P (i+1))^2 ≤ (a i+a (i+1))*(839808*D) := by
    have q := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ J from (mem_Ico.mp r).2)
    have c : 2*(2^(i+1)-1) < N := by have := b.small; omega
    exact (weighted_step C (w.center _) u p c F).trans_eq (by unfold a D; ring)
  have r := weighted_chain l z (by positivity : 0 ≤ 839808*D) y
  have y' : (J+1:ℝ)^2 * a J ≤ Z :=
    single_le_sum (s := Ico h (J+1)) (f := fun i : ℕ => (i+1:ℝ)^2 * a i)
      (fun i _ => mul_nonneg (sq_nonneg _) (z i)) (mem_Ico.mpr ⟨l,lt_add_one _⟩)
  have p' : (P J)^2 ≤ 5000000000 * Z * D := by
    apply (top_local C w u b F o m).trans
    apply mul_le_mul_of_nonneg_right _ v
    refine (mul_le_mul_of_nonneg_right (top_weight b m) (z J)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left y' (by norm_num)
  have t' : 0 ≤ Z := (mul_nonneg (sq_nonneg _) (z J)).trans y'
  change (P h-P J)^2 ≤ 4*Z*(839808*D) at r
  change P h ^ 2 ≤ 11000000000*Z*D
  linarith only [r,p',sq_nonneg (P h-2*P J),mul_nonneg t' v]

include C in
theorem fourth_contraction (F : X → ℝ) (v : 0 < r) (n : 2*(r-1) < N) :
    (∑ x, convolve G F r x ^ 4) ≤ ∑ x, F x ^ 4 := by
  have a (x) : convolve G F r x ^ 2 ≤ convolve G (fun y => F y ^ 2) r x := by
    have h := weighted_sq univ (peak G r x) F (fun y _ => (bounds ..).1)
    rw [peak_mass C x n] at h
    have q := mass_pos v
    unfold convolve
    rw [div_pow,div_le_div_iff₀ (by positivity) q]
    exact (mul_le_mul_of_nonneg_right h q.le).trans_eq (by ring)
  have b := (sum_le_sum (s := univ) fun x _ =>
    pow_le_pow_left₀ (sq_nonneg _) (a x) 2).trans (contraction C _ v n)
  simpa only [← pow_mul,show 2*2 = 4 from rfl] using b

include C in
omit [DecidableEq X] in
theorem near_total (U : X → ℝ) (v : 0 < r) :
    ∑ x, nearSquare G U r x ≤ (131*(r:ℝ))^3 * ∑ y, U y^2 := by
  unfold nearSquare ball
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  have e : univ.filter (fun x => G.dist x y ≤ 65*r) = ball G y (65*r) := by
    ext x
    simp [C.symm x y]
  rw [← sum_filter,e,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (C.ball_card _ _).trans (Nat.pow_le_pow_left
    (show 2*(65*r)+1 ≤ 131*r by omega) 3)


omit [DecidableEq X] in
theorem weightAt_cost (G : Ground X) (F U : X → ℝ) (A : ℝ) (k i : ℕ) (x : X) :
    weightAt G U A k i x * convolve G F (2^i) x ^ 2 ≤
      A*(i+1:ℝ)^k*convolve G F (2^i) x ^ 2 +
      (nearSquare G U (2^i) x + convolve G F (2^i) x ^ 4)/((2^i:ℕ):ℝ)^8 := by
  unfold weightAt
  rw [add_mul,div_mul_eq_mul_div]
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := near_nonneg G U (2^i) x
  linarith only [sq_nonneg (Real.sqrt (nearSquare G U (2^i) x) -
    convolve G F (2^i) x ^ 2),Real.sq_sqrt h]

theorem decay_price {x u v : ℝ} (a : 1 ≤ x) (p : 0 ≤ v) :
    x^2 * (((131*x)^3 * u + v)/x^8) ≤ (131^3*u+v)/x^3 := by
  have h := zero_lt_one.trans_le a
  have b := le_mul_of_one_le_right p (one_le_pow₀ a : 1 ≤ x^3)
  field_simp
  linarith



def highCost (F U : X → ℝ) := 131^3*(∑ x, U x^2) + ∑ x, F x^4

omit [DecidableEq X] in
theorem high_nonneg (F U : X → ℝ) : 0 ≤ highCost F U := by
  unfold highCost
  positivity

include C in
omit [DecidableEq X] in
theorem local_band_cost (F U : X → ℝ) (A : ℝ) (k : ℕ) (b : 2*(2^i-1) < N) :
    localBand G F U A k i ≤
      A*(i+1:ℝ)^k*band G F (2^i) + highCost F U / ((2^i:ℕ):ℝ)^3 := by
  let r := (2:ℕ)^i
  have p : 0 < r := by unfold r; positivity
  have u : 1 ≤ (r:ℝ) := by exact_mod_cast p
  have z := sum_le_sum (s := univ) fun x _ => weightAt_cost G F U A k i x
  rw [sum_add_distrib,← mul_sum,← sum_div,sum_add_distrib] at z
  apply (mul_le_mul_of_nonneg_left z (sq_nonneg _)).trans
  rw [mul_add,band_eq,mul_left_comm _ (A*_)]
  apply add_le_add le_rfl
  apply le_trans _ (decay_price u (sum_nonneg (s := univ) (fun x _ =>
    show 0 ≤ F x ^ 4 by positivity)) (u := ∑ x, U x ^ 2))
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (near_total C U p) (fourth_contraction C F p b)) (by positivity))
      (sq_nonneg _)


end Tent
end Gap

end PD3
