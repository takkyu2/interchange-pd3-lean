module

public import PD3.OrderFour

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Splice Two Ewens
namespace Marks
open Equiv.Perm
open Nat (factorial choose)
variable {I : Type} [Fintype I] [DecidableEq I] {i j a b : I} {S A : Finset I}
  {σ : Equiv.Perm I} {k t : ℕ} {P : Finset I}

def cube (S : Finset I) (y : I → ℝ) := ∑ i ∈ S, y i ^ 3
def quartic (S : Finset I) (y : I → ℝ) := ∑ i ∈ S, y i ^ 4

section
omit [Fintype I] [DecidableEq I]

theorem sum_ind_entry (p : i ∈ S) (f : I → ℝ) :
    ∑ j ∈ S, ind (i=j) * f j = f i := by
  rw [sum_eq_single_of_mem i p]
  · simp
  intro j _ d
  rw [ind_false d.symm,zero_mul]

theorem four_last (hi : i ∈ S) (hj : j ∈ S) (ha : a ∈ S) (y : I → ℝ) :
    ∑ b ∈ S, fourWeight i j a b * y b =
      (7+5*ind (i=j) + ind (i=a) + ind (j=a) - 2*ind (i=j)*ind (i=a))*T S y +
      (5+7*ind (i=j) - 2*ind (i=a) - 2*ind (j=a))*y a +
      (1+3*ind (j=a) - 2*ind (i=j) - 2*ind (i=j)*ind (i=a))*y i +
      (1+3*ind (i=a))*y j := by
  simp only [fourWeight,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_ind_entry hi,sum_ind_entry hj,sum_ind_entry ha,T]
  ring

theorem four_pair (hi : i ∈ S) (hj : j ∈ S) (y : I → ℝ) :
    ∑ a ∈ S, (∑ b ∈ S, fourWeight i j a b * y b) * y a =
      (7+5*ind (i=j)) * T S y ^ 2 + (2-4*ind (i=j))*y i*T S y + 2*T S y*y j +
      (5+7*ind (i=j)) * Z S y - (2+2*ind (i=j))*y i^2 - 2*y j^2 + 6*y i*y j := by
  rw [sum_congr rfl (fun a ha => congrArg (· * y a) (four_last hi hj ha y))]
  simp only [add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_ind_entry hi,sum_ind_entry hj,T,Z,pow_two]
  ring

theorem four_first (hi : i ∈ S) (y : I → ℝ) :
    ∑ j ∈ S, (∑ a ∈ S, (∑ b ∈ S, fourWeight i j a b * y b) * y a) * y j =
      7*T S y^3 + 7*T S y^2*y i - 6*T S y*y i^2 + 7*Z S y*T S y +
      13*Z S y*y i - 2*y i^3 - 2*cube S y := by
  rw [sum_congr rfl (fun j hj => congrArg (· * y j) (four_pair hi hj y))]
  simp only [add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_ind_entry hi,T,Z,cube,pow_succ,pow_zero]
  ring

theorem four_sum (S : Finset I) (y : I → ℝ) :
    ∑ i ∈ S, (∑ j ∈ S, (∑ a ∈ S,
      (∑ b ∈ S, fourWeight i j a b * y b) * y a) * y j) * y i =
      13*Z S y^2 + 7*T S y^4 + 14*Z S y*T S y^2 - 8*T S y*cube S y - 2*quartic S y := by
  rw [sum_congr rfl (fun i hi => congrArg (· * y i) (four_first hi y))]
  simp only [add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,
    T,Z,cube,quartic,pow_succ,pow_zero]
  ring


end


/-- Fourth-order identity for the cycle energy under a uniform
permutation of any finite set. The correction terms account for both
a nonzero signed total and the fourth powers of single arcs. -/
theorem second_energy (S : Finset I) (y : I → ℝ) :
    24 * (shuffle S).E (fun σ => (moment S (fun _ => 1) σ y)^2) =
      13*Z S y^2 + 7*T S y^4 + 14*Z S y*T S y^2 - 8*T S y*cube S y - 2*quartic S y := by
  rw [← four_sum]
  simp only [moment,pow_two,one_mul,sum_mul,mul_sum,Law.sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
    sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have eq (σ : Equiv.Perm I) :
      kernel σ a b * (y a * y b) * (kernel σ i j * (y i * y j)) =
        kernel σ i j * kernel σ a b * (y b * y a * y j * y i) := by ring
  simp only [eq]
  rw [Law.mul_const,← mul_assoc,kernel_four hi hj ha hb]
  ring

end Marks

end PD3
