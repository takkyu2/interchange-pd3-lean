module

public import PD3.Rate

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Contact Gap
namespace Pulse

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (S : Schedule I X) (p : I → Law Bool) (l : List I) (w : I → Bool)
  {x y a b : X} {i : I} {G : Ground X} {d q : ℝ}

open Two Splice

variable (P : Finset X) (test : (I → Bool) → Prop) (x y : X) (r : ℕ) (D : ℝ)
  {k j : ℕ} {pre : List I}

variable {g : ℕ}

def upper :=
  let T := total (flow S p l w) (turn S w) P
  volume (turn S w) P ^ 2 / ((r:ℝ)^2 * max D T)

def lower (g : ℕ) :=
  let T := total (flow S p l w) (turn S w) P
  volume (turn S w) P ^ 2 / ((r:ℝ)^2 * (T + 32*g))

theorem divisor_pos (h : 0 < D) (i : I) : 0 < divisor S p l w P D i :=
  h.trans_le (le_max_left ..)

theorem mo (h : 0 < D) (i : I) : 0 ≤ multiplier S p l w P r D i := by
  have a := divisor_pos S p l w P D h i
  unfold multiplier
  positivity

theorem upper_nonneg (h : 0 < D) : 0 ≤ upper S p l w P r D := by
  have a : 0 < max D (total (flow S p l w) (turn S w) P) := h.trans_le (le_max_left ..)
  unfold upper
  positivity

theorem upper_cap (u : 0 < r) (h : 0 < D) :
    upper S p l w P r D ≤ vol X^2 / ((r:ℝ)^2 * D) := by
  have k : volume (turn S w) P ≤ vol X := Nat.cast_le.mpr (card_le_univ _)
  unfold upper
  have v : 0 ≤ volume (turn S w) P := Nat.cast_nonneg _
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < (r:ℝ)^2 * D)
    (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ v k 2) (by positivity))

theorem max_weight (u : 0 < r) (h : 0 < D) (i : I) :
    multiplier S p l w P r D i ≤ upper S p l w P r D := by
  unfold multiplier upper divisor
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by
    have : 0 < max D (total (flow S p l w) (turn S w) P) := h.trans_le (le_max_left ..)
    positivity) (mul_le_mul_of_nonneg_left
      (max_le_max_left _ (le_max_left ..)) (by positivity))

theorem min_weight (u₀ : 0 < r) (h : 0 < D) (o : S.order = pre ++ l) (d : i ∈ l)
    (a : offer S l w P x y k j i) (n : ∀ w, Network (flow S p l w))
    (s : small (turn S w) P g) (v : D ≤ total (flow S p l w) (turn S w) P) :
    lower S p l w P r g ≤ multiplier S p l w P r D i := by
  obtain ⟨u,b⟩ := a
  have y' := nearby S p l w b
  unfold output at u y'
  rw [iterate_succ_apply',iterate_succ_apply'] at u y'
  have c := switch_price (n w) (n (flip w i)) y' u (post S l w x y o d b) s
  have k' : total (flow S p l w) (turn S w) P ≤ total (flow S p l w) (turn S w) P + 32*g :=
    le_add_of_nonneg_right (by positivity)
  unfold lower multiplier
  have z := divisor_pos S p l w P D h i
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (max_le (v.trans k') (max_le k' c)) (by positivity))

theorem weight_nn (h : 0 < D) (k j : ℕ) (i : I) :
    0 ≤ weight S p l w P test x y r D k j i := by
  unfold weight
  split
  · exact mul_nonneg ((p i).nonneg _) (mo S p l w P r D h _)
  exact le_rfl

theorem row_nn (h : 0 < D) : 0 ≤ rowSum S p l w P test x y r D :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => weight_nn S p l w P test x y r D h ..

theorem gate_sum (k j : ℕ) :
    gate (flow S p l w) (turn S w) P (output S w x k) (output S w y j) =
      ∑ i ∈ l.toFinset, ind (offer S l w P x y k j i) * pay p w i := by
  unfold gate flow
  by_cases b : allowed (turn S w) P (output S w x k) (output S w y j)
  · simp only [offer,b,true_and]
    unfold allowed at b
    rw [ite_eq_left b]
  simp only [offer,b,false_and,ind_false,not_false_eq_true,zero_mul,sum_const_zero]
  unfold allowed at b
  rw [ite_eq_right b]

theorem seg (a : Long (turn S w) x r) (b : Long (turn S w) y r) :
    segment (flow S p l w) (turn S w) P x y r =
    ∑ k ∈ range r, ∑ j ∈ range r, ∑ i ∈ l.toFinset,
      ind (offer S l w P x y k j i) * pay p w i := by
  rw [segment_sum _ P a b]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => gate_sum S p l w P x y k j

theorem row_max (u : 0 < r) (h : 0 < D) (a : Long (turn S w) x r) (b : Long (turn S w) y r) :
    rowSum S p l w P test x y r D ≤
      segment (flow S p l w) (turn S w) P x y r * upper S p l w P r D := by
  rw [seg S p l w P x y r a b]
  simp only [rowSum,sum_mul]
  apply sum_le_sum; intro k _
  apply sum_le_sum; intro j _
  apply sum_le_sum; intro i _
  unfold weight
  split
  next e =>
    rw [ind_true e.2.2,one_mul]
    exact mul_le_mul_of_nonneg_left (max_weight S p l w P r D u h i) ((p i).nonneg _)
  exact mul_nonneg (mul_nonneg (ind_mem _).1 ((p _).nonneg _))
    (upper_nonneg S p l w P r D h)

def Robust (w : I → Bool) :=
  test w ∧ ∀ k j i, k < r → j < r → i ∈ l → usable S l w (output S w x k) (output S w y j) i →
    test (flip w i)

theorem row_min (u₀ : 0 < r) (h : 0 < D) (o : S.order = pre ++ l)
    (n : ∀ w, Network (flow S p l w))
    (s : small (turn S w) P g) (v : D ≤ total (flow S p l w) (turn S w) P)
    (a : Long (turn S w) x r) (b : Long (turn S w) y r) (t : Robust S l test x y r w) :
    segment (flow S p l w) (turn S w) P x y r * lower S p l w P r g ≤
      rowSum S p l w P test x y r D := by
  rw [seg S p l w P x y r a b]
  simp only [rowSum,sum_mul]
  apply sum_le_sum; intro k hk
  apply sum_le_sum; intro j hj
  apply sum_le_sum; intro i hi
  have d := List.mem_toFinset.mp hi
  by_cases c : offer S l w P x y k j i
  · have u : accept S l w P test x y k j i :=
      ⟨t.1,t.2 _ _ _ (mem_range.mp hk) (mem_range.mp hj) d c.2,c⟩
    rw [ind_true c,one_mul,weight,ite_eq_left u]
    exact mul_le_mul_of_nonneg_left (min_weight S p l w P x y r D u₀ h o d c n s v) ((p i).nonneg _)
  rw [ind_false c,zero_mul,zero_mul]
  exact weight_nn S p l w P test x y r D h ..

end Pulse

end PD3
