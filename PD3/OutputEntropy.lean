module

public import PD3.Hellinger

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}
namespace Damped
variable {A U V Z : Finset S} {r : ℝ} {x y : S}

def entropyBound (Z : Finset S) := Real.log (Z.card+1:ℝ) + 1

def outputEntropy (c : Wiring S G) (p : G → Law Bool) (P A Z : Finset S) (r : ℝ) (x : S) :=
  ∑ z ∈ Z, info (landed c p P A r x z)

def variation (c : Wiring S G) (p : G → Law Bool) (P A Z : Finset S)
    (r : ℝ) (x y : S) :=
  ∑ z ∈ Z, |landed c p P A r y z - landed c p P A r x z|

omit [DecidableEq S] [Fintype S] in
theorem entropy_ge (Z : Finset S) : 1 ≤ entropyBound Z :=
  le_add_of_nonneg_left (Real.log_nonneg (by simp))

variable (h : Grounded c p P) (a : 0 ≤ r)
include h a

theorem output_nonneg (A Z : Finset S) (x : S) : 0 ≤ outputEntropy c p P A Z r x :=
  sum_nonneg fun _ _ => info_nonneg (landed_nonneg h a _ _ _) (landed_one h a _ _ _)

theorem output_bound (A Z : Finset S) (x : S) :
    outputEntropy c p P A Z r x ≤ entropyBound Z := by
  let M : ℝ := Z.card+1
  have b : 1 ≤ M := by unfold M; simp
  refine (sum_le_sum (s := Z) fun z _ => info_bound (landed_nonneg h a A x z) b).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,entropyBound]
  apply add_le_add
  · exact mul_le_of_le_one_left (Real.log_nonneg b) (landed_mass h a A Z x)
  rw [← mul_div_assoc,mul_one]
  exact div_le_one_of_le₀ (by unfold M; linarith) (by linarith)

theorem output_zero (A Z : Finset S) (b : x ∈ P) :
    outputEntropy c p P A Z r x = 0 := by
  refine sum_eq_zero fun z _ => ?_
  rw [at_stop h a _ _ b]
  by_cases l : x = z <;> simp [l,info]

theorem root_cs (A Z : Finset S) (x y : S) :
    variation c p P A Z r x y ^ 2 ≤
      4 * ∑ z ∈ Z, (Real.sqrt (landed c p P A r y z) - Real.sqrt (landed c p P A r x z))^2 := by
  let u := landed c p P A r x
  let v := landed c p P A r y
  let f z := (Real.sqrt (v z) + Real.sqrt (u z))
  let g z := |Real.sqrt (v z) - Real.sqrt (u z)|
  have n (z) : 0 ≤ u z := landed_nonneg h a _ _ _
  have m (z) : 0 ≤ v z := landed_nonneg h a _ _ _
  have q (z) : |v z-u z| = f z * g z := by
    rw [show v z-u z = (Real.sqrt (v z)+Real.sqrt (u z)) *
      (Real.sqrt (v z)-Real.sqrt (u z)) by
        rw [← sq_sub_sq,Real.sq_sqrt (m _),Real.sq_sqrt (n _)],
      abs_mul,abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have e : ∑ z ∈ Z, (f z)^2 ≤ 4 := by
    have q (z) : f z ^ 2 ≤ 2*v z + 2*u z := by
      unfold f
      linarith only [sq_nonneg (Real.sqrt (v z)-Real.sqrt (u z)),Real.sq_sqrt (m z),
        Real.sq_sqrt (n z)]
    refine (sum_le_sum (fun z _ => q z)).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    linarith only [show ∑ z ∈ Z, u z ≤ 1 from landed_mass h a A Z x,
      show ∑ z ∈ Z, v z ≤ 1 from landed_mass h a A Z y]
  change (∑ z ∈ Z, |v z-u z|)^2 ≤ _
  simp only [q]
  refine (sum_mul_sq_le_sq_mul_sq Z f g).trans
    ((mul_le_mul_of_nonneg_right e (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_)
  simp only [g,sq_abs,u,v]

theorem variation_row (A Z : Finset S) (b : x ∉ P) :
    (joint p).E (fun w => variation c p P A Z r x (c.perm w x) ^ 2) ≤
      4 * (outputEntropy c p P A Z r x +
        (if x ∈ A then r*outputEntropy c p P A Z r x else 0) -
        transition c p (outputEntropy c p P A Z r) x) := by
  let d := if x ∈ A then r else 0
  let f z w := landed c p P A r (c.perm w x) z
  have q (z : S) := root_mean (joint p) (f z) (fun _ => landed_nonneg h a _ _ _)
    (landed_nonneg h a A x z) (show 0 ≤ d from by unfold d; split <;> simp [a])
    (by simpa only [d,ite_mul,zero_mul,transition,f] using transport h a A z b)
  refine ((joint p).mono fun w => root_cs h a A Z x (c.perm w x)).trans ?_
  rw [Law.const_mul,Law.sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (sum_le_sum (fun z _ => q z)).trans_eq ?_
  by_cases t : x ∈ A <;> simp [outputEntropy,transition,Law.sum,sum_sub_distrib,
    sum_add_distrib,← mul_sum,f,d,t]

end Damped

end Current

end PD3
