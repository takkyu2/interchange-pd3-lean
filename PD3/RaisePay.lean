module

public import PD3.EntryCoefficient

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind Pulse Pin TraceArc MarkedCurrent PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s C A H B : ℝ} {n r m k M : ℕ} {R : ℕ → ℕ} {u : ℕ → ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {ω : Ω}
  {W : Finset I → ℕ → ℝ}

def raisePay (f : Payoff I) (e : ℕ) : Payoff I := fun S σ a y => (f S σ a y)^e

omit [Fintype I] [DecidableEq I] in
theorem raise_bd {f : Payoff I} (h : BoundedTest f A) (e : ℕ) :
    BoundedTest (raisePay f e) (A^e) := by
  intro S σ a y
  rw [raisePay,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h ..) e

omit [Fintype I] [DecidableEq I] in
theorem raise_reg {f : Payoff I} (h : BoundedTest f A) (p : Regular f H) (e : ℕ) :
    Regular (raisePay f e) (H*e*A^(e-1)) := by
  intro S σ a b c d u v hu hv x y
  refine (abs_pow_sub_pow_le ..).trans ?_
  have z := p S σ a b c d u v hu hv x y
  have t := max_le (h S σ a b) (h S σ c d)
  have k := mul_le_mul_of_nonneg_right z (Nat.cast_nonneg e (α := ℝ))
  have z₀ : 0 ≤ max |f S σ a b| |f S σ c d| := le_trans (abs_nonneg _) (le_max_left ..)
  have hh := mul_le_mul k (pow_le_pow_left₀ z₀ t (e-1))
    (pow_nonneg z₀ _) ((by positivity : (0:ℝ) ≤ |f S σ a b-f S σ c d| * e).trans k)
  exact hh.trans_eq (by ring)

def raised (W : Finset I → ℕ → ℝ) (C : ℝ) (e : ℕ) := raisePay (blockPay W C) e

omit [DecidableEq I] in
theorem remove_raised (h : ∀ S k, |W S k| ≤ 1) (p : 0 < C)
    (s : ℝ) (n : ℕ) (ω : Ω) (x : I → Point 3 n) (S : Finset I)
    (σ : Equiv.Perm I) (b : I → ℝ) (e : ℕ) :
    |moment S (W S) σ (entries s n ω x) ^ e -
      raised W C e S σ b (entries s n ω x)| ≤
      (2*((Fintype.card I:ℝ)^2)^e / C^2) * crest s n ω^(e+1) := by
  have u := crest_nn s n ω
  by_cases z : crest s n ω ≤ C^2
  · have t : truncateAt C ∘ entries s n ω x = entries s n ω x := by
      refine funext fun i => truncate_id ?_
      exact le_of_sq_le_sq (by rw [sq_abs]; exact (entries_sq _ _ _ _ i).trans z) p.le
    rw [raised,raisePay,blockPay,t,sub_self,abs_zero]
    positivity
  have v := (not_le.mp z).le
  have r := (bounded_block h p.le S σ b (entries s n ω x)).trans
    (mul_le_mul_of_nonneg_left v (sq_nonneg _))
  rw [raised,raisePay]
  refine (abs_sub ..).trans ?_
  rw [abs_pow,abs_pow]
  refine (add_le_add (pow_le_pow_left₀ (abs_nonneg _) (entries_moment x σ S (h _)) e)
    (pow_le_pow_left₀ (abs_nonneg _) r e)).trans ?_
  rw [← two_mul,mul_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),pow_succ]
  exact (mul_le_mul_of_nonneg_left v (by positivity :
    0 ≤ 2 * (((Fintype.card I:ℝ)^2)^e * crest s n ω^e))).trans_eq (by ring)

end Marks

end PD3
