module

public import Toth34.Products
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers
namespace Flags

variable {I : Type} [DecidableEq I] [Fintype I] {p q : ℝ}

/-- The flag law is a device for decomposing the given mesh law. Only
the answer at a flagged gate may be nontrivial under the second law. -/
def marks (I : Type) [DecidableEq I] [Fintype I] (q p : ℝ) :=
  joint (fun _ : I => Law.coin (q/p))

def rates (p : ℝ) (h : I → Bool) (i : I) :=
  Law.coin (if h i then p else 0)

omit [Fintype I] [DecidableEq I] in
theorem row (a : 0 ≤ q) (b : q ≤ p) (c : 0 < p) (d : p ≤ 1)
    (f : Law Bool) (e : f.mass true = q) (v : Bool) :
    (Law.coin (q/p)).E (fun u => (Law.coin (if u then p else 0)).mass v) = f.mass v := by
  have j : 0 ≤ q/p := div_nonneg a c.le
  have k : q/p ≤ 1 := (div_le_one c).mpr b
  have g : f.mass false = 1-q := by linarith [f.bool_norm]
  cases v <;>
    simp only [Law.E,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
      Law.coin_true j k,Law.coin_false j k,Law.coin_true c.le d,Law.coin_false c.le d,
      Law.coin_true le_rfl zero_le_one,Law.coin_false le_rfl zero_le_one,e,g] <;>
    field_simp <;> ring

theorem combine (a : 0 ≤ q) (b : q ≤ p) (c : 0 < p) (d : p ≤ 1)
    (f : I → Law Bool) (e : ∀ i, (f i).mass true = q) (F : (I → Bool) → ℝ) :
    (marks I q p).E (fun h => (joint (rates p h)).E F) = (joint f).E F := by
  have t (w : I → Bool) :
      (marks I q p).E (fun h => (joint (rates p h)).mass w) = (joint f).mass w := by
    unfold marks
    rw [show (fun h : I → Bool => (joint (rates p h)).mass w) =
      (fun h => ∏ i, (Law.coin (if h i then p else 0)).mass (w i)) from rfl,
      joint_prod (fun _ : I => Law.coin (q/p)) (fun (i : I) (u : Bool) => (Law.coin (if u then p else 0)).mass (w i))]
    exact prod_congr rfl fun i _ => row a b c d _ (e i) _
  simp only [Law.E] at t ⊢
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => by simp only [← mul_assoc,← sum_mul,t]

theorem status {h w : I → Bool} (u : 0 < (joint (rates p h)).mass w)
    {i : I} (r : w i = true) : h i = true := by
  by_contra e
  apply u.ne'
  apply prod_eq_zero (mem_univ i)
  simp [rates,r,e,Law.coin]

omit [Fintype I] [DecidableEq I] in
theorem both (a : 0 < p) (b : p ≤ 1/2) {h : I → Bool} {i : I}
    (e : h i = true) (v : Bool) : p ≤ (rates p h i).mass v := by
  have l : p ≤ 1 := by linarith
  cases v <;> simp [rates,e,Law.coin_true a.le l,Law.coin_false a.le l]
  linarith

theorem actual (a : 0 < p) (b : p ≤ 1/2) {h w : I → Bool}
    (u : 0 < (joint (rates p h)).mass w) (i : I) :
    p ≤ (rates p h i).mass (w i) := by
  by_cases e : h i = true
  · exact both a b e _
  have v := mt (status u) e
  simp [rates,e,Bool.eq_false_iff.mpr v,Law.coin]
  linarith

end Flags

end PD3
