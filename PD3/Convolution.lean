module

public import PD3.BallSum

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

theorem lift_sum (u : Coord 3) (f : X → ℝ) (p : 2*(r-1) < N) :
    convolve G f r (C.proj u) =
      (∑ k ∈ range r, ∑ v ∈ box k, f (C.proj (u+v))) / mass r := by
  rw [convolve,peak_total]
  congr 1
  refine sum_congr rfl fun k e => ball_sum C _ _ ?_
  have := mem_range.mp e
  omega

include C in
theorem commute (f : X → ℝ) (x : X) (p : 2*(r-1) < N) (q : 2*(R-1) < N) :
    convolve G (convolve G f r) R x = convolve G (convolve G f R) r x := by
  rw [← C.repr x,lift_sum C _ _ q,lift_sum C _ _ p]
  simp only [lift_sum C _ _ p,lift_sum C _ _ q,div_eq_mul_inv,← sum_mul]
  rw [mul_right_comm]
  congr 2
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [add_right_comm]

include C in
theorem kernel_one (n : 0 < N) (f : X → ℝ) (x : X) : convolve G f 1 x = f x := by
  rw [← C.repr x,lift_sum C _ _ (by simpa using n : 2*(1-1) < N)]
  have h : box 0 = {0} := by ext v; simp [box,Close,funext_iff]
  simp [h,mass,C.repr]

omit [DecidableEq X] in
include C in
theorem weight_symmetric (r : ℕ) (x y : X) : weight G r x y = weight G r y x := by
  simp only [weight,peak,C.symm x y]

omit [DecidableEq X] in
include C in
theorem pair (f g : X → ℝ) (r : ℕ) :
    ∑ x, convolve G f r x * g x = ∑ x, f x * convolve G g r x := by
  simp only [convolve,div_eq_mul_inv,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  refine sum_congr rfl fun y _ => ?_
  rw [peak,peak,C.symm]
  ring

end Tent
end Gap

end PD3
