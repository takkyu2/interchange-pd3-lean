module

public import PD3.Probe

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap
namespace Probe

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X)


def price (q : ℝ) (u : I × X) :=
  2*ind (u.1 = D.i₀) + 2*q*ind ((D.C₀.edge u.1).Touch u.2)

omit [Fintype X] [DecidableEq X] in
theorem price_nonneg {q : ℝ} (hq : 0 ≤ q) (u : I × X) : 0 ≤ D.price q u :=
  add_nonneg (mul_nonneg (by norm_num) (ind_mem _).1)
    (mul_nonneg (mul_nonneg (by norm_num) hq) (ind_mem _).1)

theorem e_eq {q : ℝ} (r : ∀ i, (D.p i).mass true = q) (u : I × X) :
    D.e u = (1-q)*(D.h (D.perm false u)-D.h u)^2 + q*(D.h (D.perm true u)-D.h u)^2 := by
  rw [e,D.row_mean u (fun y => (D.h y-D.h u)^2),r]

theorem harm_eq (a : D.Active) {q : ℝ} (r : ∀ i, (D.p i).mass true = q)
    {u : I × X} (d : u.1 ≠ D.i₀) :
    D.h u = (1-q)*D.h (D.perm false u) + q*D.h (D.perm true u) := by
  have t := D.harm a d
  rw [Current.transition,D.row_mean,r] at t
  exact t

theorem local_change {a b h q : ℝ} (f : h = (1-q)*a + q*b)
    (u : q ≤ 1/2) :
    (a-h)^2 ≤ 2*q*((1-q)*(a-h)^2 + q*(b-h)^2) := by
  rw [f]
  nlinarith only [mul_nonneg (sq_nonneg (q*(a-b))) (show 0 ≤ 1-2*q by linarith)]

theorem step_price (a : D.Active) {q : ℝ} (hq : 0 ≤ q) (u : q ≤ 1/2)
    (r : ∀ i, (D.p i).mass true = q) (z : I × X) :
    (D.h (D.perm false z) - D.h z)^2 ≤ D.price q z * D.e z := by
  by_cases d : z.1 = D.i₀
  · have h : 2 ≤ D.price q z := by
      rw [price,ind_true d,mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (ind_mem _).1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (D.e_nonneg z))
    rw [D.e_eq r]
    nlinarith only [mul_nonneg hq (sq_nonneg (D.h (D.perm true z)-D.h z)),
      mul_nonneg (show 0 ≤ 1-2*q by linarith) (sq_nonneg (D.h (D.perm false z)-D.h z))]
  by_cases t : (D.C₀.edge z.1).Touch z.2
  · rw [price,ind_false d,ind_true t,mul_zero,zero_add,mul_one,D.e_eq r]
    exact local_change (D.harm_eq a r d) u
  have c : D.perm true z = D.perm false z := by
    obtain ⟨i,x⟩ := z
    exact (D.C₀.fixed _ i x t).trans (D.C₀.fixed _ i x t).symm
  have e := D.harm_eq a r d
  rw [c] at e
  have f : D.h (D.perm false z) = D.h z := by linarith
  rw [f,sub_self,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (D.price_nonneg hq z) (D.e_nonneg z)

theorem weighted_cauchy {α : Type} (S : Finset α) (a b f : α → ℝ)
    (ap : ∀ i, 0 ≤ a i) (bp : ∀ i, 0 ≤ b i)
    (h : ∀ i ∈ S, f i ^ 2 ≤ a i * b i) :
    (∑ i ∈ S, f i)^2 ≤ (∑ i ∈ S, a i) * (∑ i ∈ S, b i) := by
  have l : |∑ i ∈ S, f i| ≤ ∑ i ∈ S, Real.sqrt (a i) * Real.sqrt (b i) := by
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
    rw [← Real.sqrt_mul (ap _),← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (h i hi)
  have d := sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (b i))
  simp only [Real.sq_sqrt (ap _), Real.sq_sqrt (bp _)] at d
  simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) l 2).trans d

def atStep (x : X) (j : ℕ) := (D.perm false)^[j] (D.i₀,x)

def charge (x : X) := ∑ j ∈ range (Fintype.card I), D.e (D.atStep x j)

theorem charge_nonneg (x : X) : 0 ≤ D.charge x :=
  sum_nonneg fun _ _ => D.e_nonneg _

theorem track_price (a : D.Active) {q : ℝ} (hq : 0 ≤ q) (u : q ≤ 1/2)
    (r : ∀ i, (D.p i).mass true = q) (x : X) {K : ℝ}
    (h : (∑ j ∈ range (Fintype.card I), D.price q (D.atStep x j)) ≤ K)
    (n : ℕ) (hn : n ≤ Fintype.card I) :
    (D.h (D.atStep x n) - D.h₀ x)^2 ≤ K * D.charge x := by
  let g := fun j => D.h (D.atStep x j)
  have e := weighted_cauchy (range n) (fun j => D.price q (D.atStep x j))
    (fun j => D.e (D.atStep x j)) (fun j => g (j+1) - g j)
    (fun j => D.price_nonneg hq _) (fun j => D.e_nonneg _) (by
      intro i _
      simp only [g,atStep,iterate_succ_apply']
      exact D.step_price a hq u r _)
  rw [sum_range_sub] at e
  have b := range_mono hn
  have t := (sum_le_sum_of_subset_of_nonneg b
    (fun j _ _ => D.price_nonneg hq (D.atStep x j))).trans h
  exact e.trans (mul_le_mul t (sum_le_sum_of_subset_of_nonneg b
    (fun j _ _ => D.e_nonneg (D.atStep x j))) (sum_nonneg fun _ _ => D.e_nonneg _)
    ((sum_nonneg fun _ _ => D.price_nonneg hq _).trans t))

end Probe
end Gap

end PD3
