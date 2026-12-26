module

public import PD3.Crossing

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Crossing

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Crossing I X)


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

end Crossing
end Gap

namespace Gap
namespace Crossing

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Crossing I X)


theorem at_fst (x : X) (j : ℕ) :
    (D.atStep x j).1 = D.C₀.next^[j] D.i₀ := by
  rw [atStep,perm,D.C.follow]

omit [DecidableEq X] [Fintype X] in
theorem no_first (j : ℕ) (b : 0 < j) (s : j < Fintype.card I) :
    D.C₀.next^[j] D.i₀ ≠ D.i₀ := fun t => not_le.mpr s (Nat.le_of_dvd b (D.C.divides j t))

theorem at_next (x : X) (j : ℕ) :
    D.atStep x (j+1) = D.perm false (D.atStep x j) := iterate_succ_apply' ..

theorem at_entry (x : X) : D.atStep x 0 = (D.i₀,x) := rfl

/-- All rows are charged exactly once by following the forced switches
and passing straight through the other ones for a single period. -/
theorem track_onto (u : I × X) :
    ∃ x : X, ∃ j < Fintype.card I, D.atStep x j = u := by
  obtain ⟨i,z⟩ := u
  obtain ⟨j,hj,b⟩ := D.C₀.reaches D.i₀ i
  obtain ⟨⟨k,x⟩,l⟩ := ((D.perm false).surjective.iterate j) (i,z)
  refine ⟨x,j,hj,?_⟩
  have m := l
  rw [perm,D.C.follow] at m
  have eq : k = D.i₀ := (D.C₀.next.injective.iterate j) ((Prod.mk.inj m).1.trans b.symm)
  rw [eq] at l
  exact l

theorem charges (a : D.Active) : ∑ x, D.charge x ≤ 2 := by
  let f : X × Fin (Fintype.card I) → I × X := fun z => D.atStep z.1 z.2
  have b : Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_,by simp [mul_comm]⟩
    intro v
    obtain ⟨x,j,l,e⟩ := D.track_onto v
    exact ⟨(x,⟨j,l⟩),e⟩
  have h := (Equiv.sum_comp (Equiv.ofBijective f b) D.e).trans_le (D.total_e a)
  rw [Fintype.sum_prod_type] at h
  simp only [charge,sum_range]
  exact h

theorem track_clear (t : D.z ∉ D.P) {u : I × X} (h : u ∈ D.read)
    (d : (D.perm false u).1 ≠ D.i₀) : D.perm false u ∈ D.read := by
  have e : D.perm false u = D.C₀.perm D.w u := D.fixed h (fun _ => false)
  rw [e] at d ⊢
  rcases Current.pair_step h D.target with h|h|h
  · exact h
  · exact False.elim (d ((in_face ..).mp h).1)
  exact False.elim (d ((congrArg Prod.fst h).trans (D.far_tip t).1))

theorem track_start (t : D.z ∉ D.P) {x : X} {j : ℕ} (s : j < Fintype.card I)
    (e : D.atStep x j ∉ D.read) : (D.i₀,x) ∉ D.read := by
  induction j with
  | zero => exact e
  | succ j ih =>
    refine ih (by omega) fun h => e ?_
    rw [D.at_next]
    exact D.track_clear t h (by
      rw [← D.at_next,D.at_fst]
      exact D.no_first _ (Nat.succ_pos _) s)

theorem track_free {x : X} {j : ℕ} (s : j < Fintype.card I)
    (e : (D.i₀,x) ∉ D.read) : D.atStep x j ∉ D.read := by
  induction j with
  | zero => exact e
  | succ j ih =>
    rw [D.at_next]
    intro k
    apply ih (by omega)
    refine D.bypass (fun _ => false) k ?_
    change D.perm false (D.atStep x j) ∉ D.P
    rw [← D.at_next]
    intro g
    exact D.no_first _ (Nat.succ_pos _) s
      ((D.at_fst x _).symm.trans ((in_face ..).mp g).1)

end Crossing
end Gap

end PD3
