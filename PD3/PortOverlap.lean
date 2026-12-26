module

public import PD3.PortScale
public import PD3.PortBudget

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

variable {E : Bond X → ℝ} {a b t : ℝ}

def boxSum (G : Ground X) (E : Bond X → ℝ) (x : X) (r : ℕ) :=
  ∑ e ∈ G.edges, ind (G.dist x e.x ≤ r) * E e

omit [Fintype X] [DecidableEq X] in
theorem box_nn (h : ∀ e ∈ G.edges, 0 ≤ E e) : 0 ≤ boxSum G E x r :=
  sum_nonneg fun e m => mul_nonneg (ind_mem _).1 (h e m)

omit [Fintype X] in
theorem charge_bound {f : X → ℝ} (h : ∀ e ∈ G.edges, G.dist x e.x ≤ r → e.cost O f ≤ E e) :
    Grid.charge G O f x r ≤ boxSum G E x r := by
  apply sum_le_sum
  intro e m
  by_cases y : G.dist x e.x ≤ r
  · exact mul_le_mul_of_nonneg_left (h e m y) (ind_mem _).1
  rw [ind_false y,zero_mul,zero_mul]

include C in
omit [DecidableEq X] in
theorem box_total (h : ∀ e ∈ G.edges, 0 ≤ E e) (r : ℕ) :
    ∑ x, boxSum G E x r ≤ size r * ∑ e ∈ G.edges, E e := by
  unfold boxSum
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro e m
  rw [← sum_mul,hits_sum]
  apply mul_le_mul_of_nonneg_right _ (h e m)
  have l : univ.filter (fun x => G.dist x e.x ≤ r) ⊆ ball G e.x r :=
    fun x hx => mem_ball.mpr ((C.symm e.x x).trans_le (mem_filter.mp hx).2)
  unfold size
  exact_mod_cast (card_le_card l).trans (C.ball_card _ _)

def overlap (G : Ground X) (B j : ℕ) (E : Bond X → ℝ) (x : X) :=
  ∑ i ∈ range (j+1), (tariff B^i)⁻¹ * boxSum G E x (reach B i)

omit [Fintype X] [DecidableEq X] in
theorem one_box (b : 0 < B) (h : ∀ e ∈ G.edges, 0 ≤ E e) (u : i ≤ j) :
    (tariff B^i)⁻¹ * boxSum G E x (reach B i) ≤ overlap G B j E x := by
  have z := zero_le_one.trans (tariff_one b)
  exact single_le_sum (f := fun k => (tariff B^k)⁻¹ * boxSum G E x (reach B k))
    (fun _ _ => mul_nonneg (by positivity) (box_nn h)) (mem_range.mpr (Nat.lt_succ_of_le u))

include C in
omit [DecidableEq X] in
theorem overlap_total (b : 100000 ≤ B) (h : ∀ e ∈ G.edges, 0 ≤ E e) (j : ℕ) :
    ∑ x, overlap G B j E x ≤ 2*capacityCost B * ∑ e ∈ G.edges, E e := by
  have z := zero_le_one.trans (tariff_one (show 0 < B by omega))
  have t := sum_nonneg h
  unfold overlap
  rw [sum_comm]
  refine le_trans (b := ∑ i ∈ range (j+1), capacityCost B * (1/2:ℝ)^i *
    ∑ e ∈ G.edges, E e) (sum_le_sum fun i _ => ?_) ?_
  · rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (box_total C h _) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (size_le b i) t
  rw [← sum_mul,← mul_sum,mul_comm 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (geometric_le (by norm_num) le_rfl _) (by unfold capacityCost; positivity)) t

theorem young_bound (z : 0 < a) (u : t^2 ≤ b) (ε : ℝ) :
    2*ε*t ≤ ε^2*a + a⁻¹*b := by
  apply le_of_mul_le_mul_left _ z
  rw [mul_add,← mul_assoc a a⁻¹,mul_inv_cancel₀ z.ne',one_mul]
  linarith only [u,sq_nonneg (ε*a-t)]

end Conduct
end Gap

end PD3
