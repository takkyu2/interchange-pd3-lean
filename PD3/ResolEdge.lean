module

public import PD3.ResolLink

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

variable {B C D : ℝ} {η : S → S → ℝ} {f : S → S → S → ℝ}

def jump (a r : ℝ) (A : Finset S) (U W : S → ℝ) :=
  r * ∑ z ∈ A, (reg a (W z) - reg a (U z))^2

def toll (a r B C D : ℝ) (A : Finset S) (x y : S) (U W : S → ℝ) :=
  32 * B^2 * jump a r A U W +
    4 * (C*D)^2 * ind (x ∈ A) + 2 * (r*B)^2 * ind (y ∈ A)

def room (a B : ℝ) (A : Finset S) (e H U W : S → ℝ) :=
  ∀ z ∈ A, |e z| * H z ≤ B ∧ |e z| * U z ≤ B ∧ |e z| * W z ≤ B ∧ |e z| * a ≤ B

omit [Fintype S] in
theorem toll_bound {H U W e v : S → ℝ}
    (d : 0 < a) (m : 0 ≤ r) (cc : 0 ≤ C) (bb : 0 ≤ B)
    (h : ∀ z ∈ A, 0 ≤ H z) (u : ∀ z ∈ A, 0 ≤ U z) (j : ∀ z ∈ A, 0 ≤ W z)
    (l : r * ∑ z ∈ A, H z ≤ 1)
    (b : room a B A e H U W)
    (o : r * ∑ z ∈ A, H z * W z ≤ D)
    (g : ∀ z ∈ A, |v z - e z| ≤ C * ind (x ∈ A)) :
    ((1+r*ind (y ∈ A)) * mix r A H U e - mix r A H W v)^2 ≤ toll a r B C D A x y U W := by
  have q : |mix r A H U e| ≤ B := by
    refine le_trans ?_ (show B*(r * ∑ z ∈ A, H z) ≤ B from mul_le_of_le_one_right bb l)
    rw [mix,abs_mul,abs_of_nonneg m,mul_left_comm B,mul_sum (a := B)]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun z t => ?_)) m
    rw [abs_mul,abs_mul,abs_of_nonneg (h z t),abs_of_nonneg (u z t),mul_comm B]
    exact mul_le_mul_of_nonneg_left (b z t).2.1 (h z t)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs] at h₁
  have i (z : S) : ind (z ∈ A)^2 = ind (z ∈ A) := by simp [ind]
  have v₁ := mix_step d m (mul_nonneg cc (ind_mem _).1) h u j l b o g
  rw [mul_right_comm C, mul_pow (C*D), i] at v₁
  have v₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (r*ind (y ∈ A)))
  rw [mul_pow r,i] at v₂
  apply (split_sq _ _ (mix r A H U e)).trans
  rw [sub_sq_comm (mix r A H W v)]
  rw [add_mul, one_mul, add_sub_cancel_left, mul_pow (r*_), mul_pow r, i]
  unfold toll jump
  linarith only [v₁,v₂]

def meter (c : Wiring S G) (p : G → Law Bool) (P A : Finset S) (a r B C D : ℝ) (x y : S) :=
  toll a r B C D A x x (right c p P A r x) (right c p P A r y) +
  toll a r B C D A x y (left c p P A r y) (left c p P A r x)

def enough (c : Wiring S G) (p : G → Law Bool) (P A : Finset S) (a r B C D : ℝ)
    (η : S → S → ℝ) (f : S → S → S → ℝ) (x y : S) :=
  room a B A (η x) (left c p P A r x) (right c p P A r x) (right c p P A r y) ∧
  room a B A (η y) (right c p P A r y) (left c p P A r y) (left c p P A r x) ∧
  (r * ∑ z ∈ A, left c p P A r x z * right c p P A r y z ≤ D) ∧
  (∀ z ∈ A, |f x y z - η x z| ≤ C * ind (x ∈ A)) ∧
  (∀ z ∈ A, |f x y z - η y z| ≤ C * ind (x ∈ A))

theorem edge (h : Grounded c p P) (m : 0 ≤ r) (d : 0 < a)
    (cc : 0 ≤ C) (bb : 0 ≤ B)
    (e : enough c p P A a r B C D η f x y) :
    (anchor c p P A r η x - link c p P A r x y (f x y))^2 +
    (anchor c p P A r η y - link c p P A r x y (f x y))^2 ≤
    meter c p P A a r B C D x y := by
  obtain ⟨b,j,o,g,k⟩ := e
  apply add_le_add
  · exact toll_bound d m cc bb (fun z _ => nonneg h m A z x) (fun z _ => nonneg h m A x z)
      (fun z _ => nonneg h m A y z) (col_mass h m A x) b o g
  have w : r * ∑ z ∈ A, right c p P A r y z * left c p P A r x z ≤ D := by
    simpa only [mul_comm (right c p P A r y _)] using o
  have t := toll_bound (y := y) d m cc bb (fun z _ => nonneg h m A y z)
    (fun z _ => nonneg h m A z y) (fun z _ => nonneg h m A z x)
    (row_mass h m A y) j w k
  unfold anchor link
  rw [mix_comm, mix_comm r A (left c p P A r x)]
  exact t

end Resol
end Current

end PD3
