module

public import PD3.PortSum

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

variable {F : X → ℝ} {ν : X → ℕ}

def localSum (G : Ground X) (B k : ℕ) (F : X → ℝ) (x : X) :=
  ∑ y ∈ ball G x (reach B k), F y

def reduced (G : Ground X) (B k : ℕ) (F : X → ℝ) (x : X) :=
  (tariff B ^ k)⁻¹ * localSum G B k F x

omit [DecidableEq X] in
theorem reduced_nn (B k : ℕ) (G : Ground X) (hf : ∀ y, 0 ≤ F y) (x : X) :
    0 ≤ reduced G B k F x :=
  mul_nonneg (by unfold tariff; positivity) (sum_nonneg fun y _ => hf _)

include C in
omit [DecidableEq X] in
theorem local_total (B k : ℕ) (hf : ∀ y, 0 ≤ F y) :
    ∑ x, localSum G B k F x ≤ size (reach B k) * ∑ y, F y := by
  have e (x) : localSum G B k F x = toll G (reach B k) F x := by
    simp only [localSum,ball,sum_filter,toll,ind,ite_mul,one_mul,zero_mul]
    exact sum_congr rfl fun y _ => by rw [C.symm]
  simp_rw [e]
  exact toll_bound C _ F hf

include C in
omit [DecidableEq X] in
theorem reduced_total (b : 100000 ≤ B) (hf : ∀ y, 0 ≤ F y) (v : ∀ x, ν x ≤ j) :
    (∑ x, reduced G B (ν x) F x) ≤ 2*capacityCost B * ∑ y, F y := by
  have z := zero_le_one.trans (tariff_one (show 0 < B by omega))
  have t := sum_nonneg (s := univ) fun x _ => hf x
  refine le_trans (b := ∑ x, ∑ i ∈ range (j+1), reduced G B i F x)
    (sum_le_sum fun x _ => single_le_sum (s := range (j+1)) (f := fun i => reduced G B i F x)
      (fun i _ => reduced_nn B i G hf x) (mem_range.mpr (Nat.lt_succ_of_le (v x)))) ?_
  rw [sum_comm]
  refine le_trans (b := ∑ i ∈ range (j+1), capacityCost B * (1/2:ℝ)^i *
    ∑ x, F x) (sum_le_sum fun i _ => ?_) ?_
  · unfold reduced
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (local_total C B i hf) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (size_le b i) t
  rw [← sum_mul,← mul_sum,mul_comm 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (geometric_le (by norm_num) (by norm_num) _) (by unfold capacityCost; positivity)) t


omit [DecidableEq X] in
theorem local_one (B k : ℕ) (G : Ground X) (hf : ∀ y, 1 ≤ F y) (x : X) :
    1 ≤ localSum G B k F x :=
  (hf x).trans (single_le_sum (f := F)
    (fun z _ => zero_le_one.trans (hf z))
    (mem_ball.mpr ((G.self x).trans_le (Nat.zero_le _))))

def passage (G : Ground X) (B k : ℕ) (F : X → ℝ) (x : X) (c : ℝ) :=
  c^2 * tariff B^k * localSum G B k F x

omit [DecidableEq X] in
theorem passage_nn (G : Ground X) (B k : ℕ) (hf : ∀ y, 1 ≤ F y) (x : X) (c : ℝ) :
    0 ≤ passage G B k F x c :=
  mul_nonneg (by unfold tariff; positivity) (zero_le_one.trans (local_one B k G hf x))

theorem split_four {t c d : ℝ} (p : 0 < t) :
    c^2*t*d ≤ t⁻¹*(c^8+t^8+d^2) := by
  rw [← div_eq_inv_mul,le_div_iff₀ p]
  linarith only [sq_nonneg (c^4-t^4),sq_nonneg (c^2*t^2-d),sq_nonneg d,sq_nonneg (c^4),sq_nonneg (t^4)]

include C in
omit [DecidableEq X] in
theorem passage_estimate (b : 100000 ≤ B) (k : ℕ) (F : X → ℝ) (x : X) (c : ℝ) :
    passage G B k F x c ≤ capacityCost B * (c^8+(tariff B^k)^8) +
      reduced G B k (fun y => F y ^ 2) x := by
  let S := ball G x (reach B k)
  have tp := lt_of_lt_of_le zero_lt_one (tariff_one (show 0 < B by omega))
  let t := tariff B^k
  have p : 0 < t := pow_pos tp _
  have z := sum_le_sum (s := S) fun y _ => split_four (c := c) (d := F y) p
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_add,← mul_assoc] at z
  have m : (S.card:ℝ) ≤ size (reach B k) := by unfold size; exact_mod_cast C.ball_card x _
  have n : t⁻¹ * (S.card:ℝ) ≤ capacityCost B :=
    (mul_le_mul_of_nonneg_left m (by positivity)).trans ((size_le b k).trans
      (mul_le_of_le_one_right (by unfold capacityCost; positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))))
  exact z.trans (add_le_add (mul_le_mul_of_nonneg_right n (by positivity)) le_rfl)



include C in
omit [DecidableEq X] in
theorem passage_total (b : 100000 ≤ B) (F c : X → ℝ) (v : ∀ x, ν x ≤ j) :
    (∑ x, passage G B (ν x) F x (c x)) ≤
      capacityCost B * ((∑ x, c x^8) + ∑ x, (tariff B^(ν x))^8) +
      2*capacityCost B * ∑ x, F x^2 := by
  have p := sum_le_sum (s := univ) fun x _ => passage_estimate C b (ν x) F x (c x)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib] at p
  exact p.trans (add_le_add le_rfl (reduced_total C b (fun x => sq_nonneg (F x)) v))


end Conduct
end Gap

end PD3
