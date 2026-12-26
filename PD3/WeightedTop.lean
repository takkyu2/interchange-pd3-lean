module

public import PD3.WeightedStep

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

include C in
theorem weighted_step (h : weightedEnergy G f U E A k) (u : ∀ e ∈ G.edges, 0 ≤ E e)
    (p : 0 ≤ A) (v : 2*(2^(i+1)-1) < N) (F : X → ℝ) :
    (pairing G F f (2^i) - pairing G F f (2^(i+1)))^2 ≤
      839808*(localBand G F U A k i + localBand G F U A k (i+1))*
        (∑ e ∈ G.edges, E e) := by
  have a : 2^i ≤ (2:ℕ)^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have z : 0 < (2:ℕ)^i := by positivity
  have s₁ := pair_half C h u p z (by rwa [pow_succ'] at v) le_rfl F
  have s₂ := pair_half C h u p z (by rwa [pow_succ'] at v) a F
  let D := fun x => convolve G f (2^i) x - convolve G f (2*2^i) x
  let P := fun j => ∑ x, convolve G F (2^j) x * D x
  have s : (P i+P (i+1))^2 ≤ 2*(P i)^2 + 2*(P (i+1))^2 := by
    linarith only [sq_nonneg (P i-P (i+1))]
  rw [pair_sub C F f (by omega) v]
  simp_rw [add_mul,sum_add_distrib]
  have y : (2:ℕ)^(i+1) = 2 * 2^i := pow_succ' ..
  conv_lhs => simp only [y]
  rw [y] at s₂
  unfold P D at s
  rw [y] at s
  linarith only [s,s₁,s₂]

include C in
theorem global_from_price (h : weightedEnergy G f U E A k) (u : ∀ e ∈ G.edges, 0 ≤ E e)
    (b : RangeEnd N J) (x : X) :
    G.energy ∅ f ≤ weightAt G U A k J x * ∑ e ∈ G.edges, E e := by
  rw [mul_sum]
  exact sum_le_sum fun e w => local_price h u x J e w ((C.diameter ..).trans
    (by have := b.2; omega))

include C in
theorem top_local (h : weightedEnergy G f U E A k) (u : ∀ e ∈ G.edges, 0 ≤ E e)
    (b : RangeEnd N J) (F : X → ℝ) (o : X) (m : Moving.Top N t) :
    pairing G F (fun x => f x - level C f t o) (2^J) ^ 2 ≤
      1024*centerLoss t * localBand G F U A k J * (∑ e ∈ G.edges, E e) := by
  let g := fun x => f x-level C f t o
  have v : (N:ℝ)^2 ≤ 1024 * (↑(2^J:ℕ):ℝ)^2 := by
    rw [show (1024:ℝ) = 32^2 by norm_num,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast b.2) _
  have p := center_pos t
  have d := G.nonneg ∅ f
  have y := (contraction C g (by positivity) b.small).trans
    ((center_all C f o m).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left v p) d))
  unfold pairing
  apply (sum_mul_sq_le_sq_mul_sq ..).trans
  apply (mul_le_mul_of_nonneg_left y (sum_nonneg fun _ _ => sq_nonneg _)).trans
  have a := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left
    (global_from_price C h u b x) (sq_nonneg (convolve G F (2^J) x))
  simp only [← mul_assoc,mul_comm (_ ^ 2 : ℝ) (weightAt _ _ _ _ _ _),← sum_mul] at a
  unfold localBand
  linarith only [mul_le_mul_of_nonneg_left a
    (show 0 ≤ 1024 * centerLoss t * ((2^J:ℕ):ℝ)^2 by positivity)]


theorem top_weight (b : RangeEnd N J) (m : Moving.Top N t) :
    1024*centerLoss t ≤ 5000000000 * (J+1:ℝ)^2 := by
  have z : t ≤ J+6 := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (by
    rw [pow_add]
    have w := b.2
    have l := m.1
    omega)
  have u : (t:ℝ)^2 ≤ (6*(J+1:ℝ))^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show t ≤ 6*(J+1) by omega)) _
  unfold centerLoss
  linarith only [u,sq_nonneg (J:ℝ),Nat.cast_nonneg (α := ℝ) J]

def invStep (i : ℕ) := 1/((i+1:ℝ)*(i+2))

theorem invStep_nonneg (i : ℕ) : 0 ≤ invStep i := by unfold invStep; positivity

theorem telescoping (P : ℕ → ℝ) (l : h ≤ J) :
    ∑ i ∈ Ico h J, (P i-P (i+1)) = P h-P J := by
  rw [sum_Ico_eq_sum_range]
  have v := sum_range_sub' (fun i => P (h+i)) (J-h)
  simpa only [← Nat.add_assoc,Nat.add_sub_of_le l,add_zero] using v

theorem invStep_sum (l : h ≤ J) : ∑ i ∈ Ico h J, invStep i ≤ 1 := by
  let P (i : ℕ) := 1/(i+1:ℝ)
  have v (i : ℕ) : invStep i = P i-P (i+1) := by
    unfold invStep P
    push_cast
    rw [show (i:ℝ)+1+1 = i+2 by ring]
    field_simp
    ring
  simp_rw [v,telescoping P l]
  unfold P
  exact (sub_le_self _ (by positivity)).trans ((div_le_one (by positivity)).mpr (by simp))



theorem shift_sum (P : ℕ → ℝ) (p : ∀ i, 0 ≤ P i) (h J : ℕ) :
    (∑ i ∈ Ico h J, (P i+P (i+1))) ≤ 2*(∑ i ∈ Ico h (J+1), P i) := by
  rw [sum_add_distrib,sum_Ico_add' P h J 1,two_mul]
  apply add_le_add <;> apply sum_le_sum_of_subset_of_nonneg _
    (fun i _ _ => p i) <;> intro i e <;> simp only [mem_Ico] at * <;> omega

theorem i_weight (i : ℕ) (x y : ℝ) (u : 0 ≤ x) (v : 0 ≤ y) :
    x+y ≤ invStep i * (2*((i+1:ℝ)^2*x + ((↑(i+1:ℕ):ℝ)+1)^2*y)) := by
  unfold invStep
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  push_cast
  linarith only [u,v,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) u,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) i) v,mul_nonneg (sq_nonneg (i:ℝ)) u,
    mul_nonneg (sq_nonneg (i:ℝ)) v]



theorem weighted_chain {Q : ℝ} {P a : ℕ → ℝ} (l : h ≤ J) (p : ∀ i, 0 ≤ a i)
    (q : 0 ≤ Q) (z : ∀ i ∈ Ico h J, (P i-P (i+1))^2 ≤ (a i+a (i+1))*Q) :
    (P h-P J)^2 ≤ 4*(∑ i ∈ Ico h (J+1), (i+1:ℝ)^2 * a i)*Q := by
  let b := fun i : ℕ => (i+1:ℝ)^2 * a i
  have u (i : ℕ) : 0 ≤ b i := mul_nonneg (sq_nonneg _) (p i)
  let c := fun i => 2*(b i+b (i+1))*Q
  have v (i : ℕ) : 0 ≤ c i :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (u _) (u _))) q
  rw [← telescoping P l]
  apply (Probe.weighted_cauchy _ invStep c _ invStep_nonneg v
    (fun i hi => (z i hi).trans ?_)).trans
  · refine (mul_le_of_le_one_left (sum_nonneg fun i _ => v i) (invStep_sum l)).trans ?_
    unfold c
    rw [← sum_mul,← mul_sum]
    apply mul_le_mul_of_nonneg_right _ q
    exact (mul_le_mul_of_nonneg_left (shift_sum b u h J)
      (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by unfold b; ring)
  rw [show c i = 2*(b i+b (i+1))*Q from rfl,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (i_weight i _ _ (p _) (p _)) q


end Tent
end Gap

end PD3
