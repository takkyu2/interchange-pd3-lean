module

public import PD3.Hellinger

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route
namespace Current
namespace Resol
open Damped
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {P A : Finset S} {x y z : S} {r t a b : ℝ}

def reg (a x : ℝ) := Real.sqrt (x+a)
def grad (a x : ℝ) := Real.log (x+a) - Real.log a
def ent (a x : ℝ) := -info (x+a) - x * (Real.log a + 1)
def adj (a x : ℝ) := x * grad a x - ent a x

theorem grad_nn (h : 0 < a) (v : 0 ≤ b) : 0 ≤ grad a b :=
  sub_nonneg.mpr (Real.log_le_log h (le_add_of_nonneg_left v))

@[simp] theorem grad_zero (a : ℝ) : grad a 0 = 0 := by simp [grad]

theorem reg_le {x y : ℝ} (h : 0 < a) (u : 0 ≤ x) (v : 0 ≤ y) :
    (reg a y - reg a x)^2 ≤ ent a y - ent a x + grad a x * (x-y) := by
  refine (root_square (add_nonneg v h.le) (add_pos_of_nonneg_of_pos u h)).trans_eq ?_
  change -info (y+a) - (y+a)*Real.log (x+a) - (y+a) + (x+a) = _
  unfold ent grad
  unfold info
  ring

theorem reg_reverse {x y : ℝ} (h : 0 < a) (u : 0 ≤ x) (v : 0 ≤ y) :
    (reg a y - reg a x)^2 ≤ adj a y - adj a x + x * (grad a x - grad a y) := by
  rw [sub_sq_comm]
  refine (reg_le h v u).trans_eq ?_
  unfold adj
  ring

theorem reg_change {x y : ℝ} (h : 0 < a) (u : 0 ≤ x) (v : 0 ≤ y) :
    (x-y)^2 ≤ 2*(x+y+2*a)*(reg a y-reg a x)^2 := by
  have e : (reg a y - reg a x)*(reg a y + reg a x) = y-x := by
    unfold reg
    rw [mul_comm,← sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  rw [sub_sq_comm x y,← e,mul_pow,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have b : reg a x ^ 2 = x + a := Real.sq_sqrt (by positivity)
  have c : reg a y ^ 2 = y + a := Real.sq_sqrt (by positivity)
  linarith only [b,c,sq_nonneg (reg a y-reg a x)]

omit [DecidableEq S] in
theorem reg_energy (c : Wiring S G) (p : G → Law Bool)
    (f F u v : S → ℝ)
    (w : ∀ x y, (f y - f x)^2 ≤ F y - F x + u x * (v x-v y)) :
    dissipation c p f ≤ ∑ x, u x * (v x - transition c p v x) := by
  refine (sum_le_sum (s := univ) fun x _ => (joint p).mono fun z =>
    w x (c.perm z x)).trans_eq ?_
  simp only [Law.add,Law.sub,Law.const,Law.const_mul,sum_add_distrib,sum_sub_distrib]
  change (∑ x, transition c p F x) - _ + _ = _
  rw [doubly,sub_self,zero_add]
  rfl


omit [Fintype G] [DecidableEq G] in
theorem sum_univ_filter (A : Finset S) (f : S → ℝ) :
    (∑ x, if x ∈ A then f x else 0) = ∑ x ∈ A, f x := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

variable (h : Grounded c p P) (m : 0 ≤ r)
include h m

theorem dirichlet_pair (A : Finset S) (z : S) (u : S → ℝ) (t : ∀ x ∈ P, u x = 0) :
    let f := fun x => kernel c p P A r x z
    (∑ x, u x * (f x - transition c p f x)) + r*(∑ x ∈ A, u x*f x) = u z := by
  intro f
  rw [mul_sum,← sum_univ_filter A,← sum_add_distrib]
  have e (x) : u x * (f x - transition c p f x) +
      (if x ∈ A then r * (u x*f x) else 0) = u x * ind (x = z) := by
    by_cases b : x ∈ P
    · simp [t x b]
    rw [← poisson h m A z b]
    unfold f
    split <;> ring
  simp only [e]
  simp [ind]

theorem adjoint_pair (A : Finset S) (z : S) (u : S → ℝ) (t : ∀ x ∈ P, u x = 0) :
    let f := fun x => kernel c p P A r z x
    (∑ x, f x * (u x - transition c p u x)) + r*(∑ x ∈ A, f x*u x) = u z := by
  intro f
  rw [← inverse h m A t z,mul_sum,← sum_univ_filter A,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [mat,LinearMap.coe_mk,AddHom.coe_mk,f]
  by_cases b : x ∈ P
  · simp [opposite h m A _ b]
  simp only [b,↓reduceIte]
  split <;> ring

theorem entropy_col (A : Finset S) (z : S) (d : 0 < a) :
    dissipation c p (fun x => reg a (kernel c p P A r x z)) ≤ grad a (kernel c p P A r z z) := by
  let f := fun x => kernel c p P A r x z
  have b (x) : 0 ≤ f x := nonneg h m A x z
  have e := dirichlet_pair h m A z (fun x => grad a (f x)) (fun x t => by
    simp [f,boundary h m A _ t])
  rw [← e]
  refine (reg_energy c p _ (fun x => ent a (f x)) _ _ (fun x y => reg_le d (b x) (b y))).trans ?_
  exact le_add_of_nonneg_right (mul_nonneg m (sum_nonneg fun x _ => mul_nonneg (grad_nn d (b x)) (b x)))

theorem entropy_row (A : Finset S) (z : S) (d : 0 < a) :
    dissipation c p (fun x => reg a (kernel c p P A r z x)) ≤ grad a (kernel c p P A r z z) := by
  let f := fun x => kernel c p P A r z x
  have b (x) : 0 ≤ f x := nonneg h m A z x
  have e := adjoint_pair h m A z (fun x => grad a (f x)) (fun x t => by
    simp [f,opposite h m A _ t])
  rw [← e]
  refine (reg_energy c p _ (fun x => adj a (f x)) _ _ (fun x y => reg_reverse d (b x) (b y))).trans ?_
  exact le_add_of_nonneg_right (mul_nonneg m (sum_nonneg fun x _ => mul_nonneg (b x) (grad_nn d (b x))))


end Resol
end Current

end PD3
