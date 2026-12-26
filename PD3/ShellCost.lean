module

public import PD3.Moving

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Moving

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j k r R : ℕ} (C : Chart 3 N G)


variable {ι : Type} {T : Finset ι} {y : ι → X} {A : ℕ}

def Thin (G : Ground X) (T : Finset ι) (y : ι → X) (A : ℕ) :=
  ∀ x (r : ℕ), 0 < r → (T.filter fun i => G.dist (y i) x ≤ 3*r).card ≤ A*r

def level (C : Chart 3 N G) (f : X → ℝ) (j : ℕ) (x : X) :=
  smooth C f (2^j-1) (C.root x)

omit [DecidableEq X] in
theorem level_zero (f : X → ℝ) (x : X) : level C f 0 x = f x := by
  rw [level,pow_zero,Nat.sub_self,smooth_zero,C.repr]

theorem level_step (f : X → ℝ) (n : 2*(2^(j+1)-1) < N) (x : X) :
    (2^j:ℝ)*(level C f j x - level C f (j+1) x)^2 ≤
      144*charge G ∅ f x (3*2^j) := by
  have u : 0 < (2:ℕ)^j := by positivity
  have t : 2^(j+1)-1 = 2*(2^j-1)+1 := by rw [pow_succ]; omega
  rw [t] at n
  have m := consecutive C f n (C.root x)
  rw [C.repr,Nat.sub_add_cancel u,← Nat.cast_add_one,Nat.sub_add_cancel u,
    Nat.cast_pow,Nat.cast_ofNat] at m
  rw [level,level,t]
  exact m

theorem weighted (f : X → ℝ) (n : 2*(2^(j+1)-1) < N) (h : Thin G T y A) :
    ∑ i ∈ T, (level C f j (y i) - level C f (j+1) (y i))^2 ≤
      144*A*G.energy ∅ f := by
  have p : ∑ i ∈ T, charge G ∅ f (y i) (3*2^j) ≤
      (A*2^j:ℝ) * G.energy ∅ f := by
    unfold charge Ground.energy
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro e _
    rw [← sum_mul,hits_sum]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h e.x (2^j) (by positivity))
      (e.cost_nonneg _ _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^j by positivity)
  rw [mul_sum]
  refine (sum_le_sum fun i _ => level_step C f n (y i)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 144)).trans_eq (by ring)

theorem capacity (f : X → ℝ) (n : 2*(2^J-1) < N) (h : Thin G T y A) :
    ∑ i ∈ T, (f (y i) - level C f J (y i))^2 ≤
      (J:ℝ)^2 * (144*A*G.energy ∅ f) := by
  let w (i : ι) (j : ℕ) := level C f j (y i) - level C f (j+1) (y i)
  have a (i : ι) : (f (y i) - level C f J (y i))^2 ≤
      J * ∑ j ∈ range J, (w i j)^2 := by
    have e := sum_mul_sq_le_sq_mul_sq (range J) (fun _ => (1:ℝ)) (w i)
    have m : ∑ j ∈ range J, w i j = f (y i) - level C f J (y i) := by
      unfold w
      rw [sum_range_sub' (fun j => level C f j (y i)),level_zero]
    simpa only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,m] using e
  refine (sum_le_sum fun i _ => a i).trans ?_
  rw [← mul_sum,sum_comm,pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_card_nsmul (range J) _ (144*A*G.energy ∅ f) ?_).trans_eq (by rw [card_range,nsmul_eq_mul])
  intro j e
  have d := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ J from mem_range.mp e)
  exact weighted C f (j := j) (by omega) h

end Moving
end Gap

end PD3
