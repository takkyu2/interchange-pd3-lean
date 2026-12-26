module

public import PD3.WeightedPrice
public import PD3.PortLift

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

/-- Higher price for a rare failure of the local port comparison. -/
def rareAt (A : ℝ) (j : ℕ) := ((2*A)^(j+1))^2 * (2:ℝ)^(2^j/2:ℕ)
def rare (B J R : ℕ) (O : Finset X) (x : X) (A : ℝ) :=
  Real.sqrt (∑ j ∈ range (J+1), rareAt A j * ind (trigger C B R j O x))

theorem rareAt_nn (A : ℝ) (j : ℕ) : 0 ≤ rareAt A j := by unfold rareAt; positivity

theorem rare_sq (O : Finset X) (x : X) (A : ℝ) :
    rare C B J R O x A ^ 2 =
      ∑ j ∈ range (J+1), rareAt A j * ind (trigger C B R j O x) :=
  Real.sq_sqrt (sum_nonneg fun _ _ => mul_nonneg (rareAt_nn ..) (ind_mem _).1)

theorem rare_lower (z : 32*i ≤ 2^j) (h : trigger C B R j O x) (l : j ≤ J) (A : ℝ) :
    (2*A)^(j+1) ≤ rare C B J R O x A / ((2^i:ℕ):ℝ)^8 := by
  have v : ((2*A)^(j+1) * ((2^i:ℕ):ℝ)^8)^2 ≤ rareAt A j := by
    unfold rareAt
    rw [mul_pow]
    push_cast
    rw [← pow_mul (2:ℝ) i 8,← pow_mul (2:ℝ) (i*8) 2]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (by omega)) (sq_nonneg _)
  have t := single_le_sum (s := range (J+1))
    (f := fun j => rareAt A j * ind (trigger C B R j O x))
    (fun _ _ => mul_nonneg (rareAt_nn ..) (ind_mem _).1)
    (mem_range.mpr (Nat.lt_succ_of_le l))
  rw [ind_true h,mul_one] at t
  rw [le_div_iff₀ (by positivity)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (v.trans t))

theorem cheap_at (a : 0 ≤ A) (b : 2*A ≤ 2^k) (z : 2^j < 32*i) :
    (2*A)^(j+1) ≤ (64:ℝ)^k * (i+1:ℝ)^k := by
  apply (pow_le_pow_left₀ (by positivity) b (j+1)).trans
  rw [← pow_mul,mul_comm k _,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast (show (2:ℕ)^(j+1) ≤ 64*(i+1) by rw [pow_succ]; omega)


theorem tax_split (a : 0 ≤ A) (b : 2*A ≤ 2^k) (i : ℕ) (x : X) :
    tax C B J R O x A ≤ (1+64^k)*(i+1:ℝ)^k +
      rare C B J R O x A/((2^i:ℕ):ℝ)^8 := by
  let M := 64^k*(i+1:ℝ)^k + rare C B J R O x A/((2^i:ℕ):ℝ)^8
  have p : 0 ≤ rare C B J R O x A := Real.sqrt_nonneg _
  have w : 0 ≤ M := by unfold M; positivity
  have u (j : ℕ) (e : j ∈ range (J+1)) :
      A^(j+1)*ind (trigger C B R j O x) ≤ (M/2)/(2:ℝ)^j := by
    by_cases t : trigger C B R j O x
    · rw [ind_true t,mul_one,div_div,le_div_iff₀ (by positivity),
        ← pow_succ',← mul_pow,mul_comm]
      rcases le_or_gt (32*i) (2^j) with l|l
      · exact (rare_lower C l t (Nat.le_of_lt_succ (mem_range.mp e)) A).trans
          (le_add_of_nonneg_left (by positivity))
      exact (cheap_at a b l).trans (le_add_of_nonneg_right (by positivity))
    rw [ind_false t,mul_zero]
    positivity
  have q := Tent.power_tail (J+1) 0 (show 0 ≤ M/2 by positivity)
  simp only [Nat.Ico_zero_eq_range,pow_zero,div_one] at q
  have z := (sum_le_sum u).trans q
  unfold tax
  have h := one_le_pow₀ (by simp : (1:ℝ) ≤ i+1) (n := k)
  unfold M at z
  linarith only [h,z]



theorem rare_sum (A : ℝ) :
    Summable (fun j : ℕ => rareAt A j * (1/2:ℝ)^(2^j)) := by
  rw [← summable_nat_add_iff 1]
  have h := (allowance_sum (sq_nonneg (2*A))).mul_left ((2*A)^2)
  refine h.congr fun i => ?_
  dsimp only [rareAt]
  rw [pow_succ (2:ℕ) i,Nat.mul_div_cancel _ (by decide : 0 < 2),
    pow_mul,← pow_mul,pow_succ (2*A) (i+1),mul_pow]
  rw [mul_comm 2 (i+1),pow_mul]
  have x := show (2:ℝ)^(2^i) * (1/2:ℝ)^(2^i) = 1 by
    rw [← mul_pow]; norm_num
  linear_combination - ((2*A)^(i+1))^2 * (2*A)^2 * (1/2:ℝ)^(2^i) * x

def rareLimit (A : ℝ) := ∑' j : ℕ, rareAt A j * (1/2:ℝ)^(2^j)

theorem rareLimit_nn (A : ℝ) : 0 ≤ rareLimit A :=
  tsum_nonneg fun i => mul_nonneg (rareAt_nn ..) (by positivity)

variable {Y : Type} [Fintype Y] (μ : Law Y) (O₀ : Y → Finset X)

theorem rare_mean (b₀ : 0 < B) (r : 0 < R)
    (w : priceFactor B * (R:ℝ)^3 * p^6 ≤ 1/2)
    (price : ∀ U, Sparse G B 2 U → U.card ≤ 6*2^J →
      μ.prob (fun o => U ⊆ O₀ o) ≤ p^U.card) (A : ℝ) (x : X) :
    (μ.E fun o => rare C B J R (O₀ o) x A ^ 2) ≤ rareLimit A := by
  simp only [rare_sq,Law.sum,Law.const_mul]
  apply le_trans _ ((rare_sum A).sum_le_tsum (range (J+1)) fun i _ =>
    mul_nonneg (rareAt_nn ..) (by positivity))
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (rareAt_nn ..)
  exact trigger_bound C μ O₀ b₀ r (Nat.le_of_lt_succ (mem_range.mp hi)) w price x



theorem rare_total (b₀ : 0 < B) (r : 0 < R)
    (w : priceFactor B * (R:ℝ)^3 * p^6 ≤ 1/2)
    (price : ∀ U, Sparse G B 2 U → U.card ≤ 6*2^J →
      μ.prob (fun o => U ⊆ O₀ o) ≤ p^U.card) (A : ℝ) :
    (μ.E fun o => ∑ x, rare C B J R (O₀ o) x A ^ 2) ≤ vol X * rareLimit A := by
  rw [Law.sum]
  refine (sum_le_sum (s := univ) (fun x _ => rare_mean C μ O₀ b₀ r w price A x)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  rfl


end Conduct
end Gap

end PD3
