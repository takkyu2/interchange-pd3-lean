module

public import PD3.OrderCount

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Splice Two Ewens
namespace Marks
open Equiv.Perm
variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {S A : Finset I} {σ : Equiv.Perm I}
open Nat (factorial choose)
variable {k t : ℕ} {P : Finset I}

theorem joint_off (a : i ∈ S) (b : j ∈ S) (d : i ≠ j) (q : k+1 ≤ S.card) :
    (shuffle S).E (fun σ => ind ((orbitIn univ σ i).card = k+1) * kernel σ i j) =
      k / ((S.card:ℝ) * (S.card-1:ℝ)) := by
  let P : Finset I := {i,j}
  have h : P ⊆ S := insert_subset a (singleton_subset_iff.mpr b)
  have g : P.card = 2 := card_pair d
  have p : i ∈ P := by simp [P]
  have l : 2 ≤ S.card := g ▸ card_le_card h
  have v (σ : Equiv.Perm I) (k : ℕ) :
      ind ((orbitIn univ σ i).card = k+1) * kernel σ i j =
        ind ((orbitIn univ σ i).card = k+1 ∧ P ⊆ orbitIn univ σ i) := by
    have e : P ⊆ orbitIn univ σ i ↔ Same σ i j := by
      unfold P
      rw [insert_subset_iff,singleton_subset_iff,
        and_iff_right (self_mem _ (mem_univ _)),orbitIn,mem_filter,and_iff_right (mem_univ _)]
      rfl
    rw [kernel,← ind_and,e]
  simp only [v]
  cases k with
  | zero =>
    have t (σ : Equiv.Perm I) : ¬((orbitIn univ σ i).card = 0+1 ∧ P ⊆ orbitIn univ σ i) := by
      intro y; have := card_le_card y.2; omega
    simp only [ind_false (t _),Law.const,Nat.cast_zero,zero_div]
  | succ k =>
    rw [joint_prob p h (by omega),g,show k+1+1-2 = k by omega]
    let m := S.card-2
    have z : S.card = m+2 := by unfold m; omega
    rw [z,Nat.add_sub_cancel,show m+2-(k+1+1) = m-k by omega]
    have e := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m)
    push_cast
    rw [show (m:ℝ)+2-1 = m+1 by ring,div_eq_div_iff (by positivity) (by positivity)]
    norm_cast
    rw [Nat.factorial_succ k,Nat.factorial_succ (m+1),Nat.factorial_succ m]
    calc
      _ = (k+1)*((m+2)*((m+1)*(m.choose k * factorial k * factorial (m-k)))) := by ring
      _ = _ := by rw [e]

def atSize (t : ℕ) (k : ℕ) := ind (k = t)

theorem by_size (S : Finset I) (y : I → ℝ) (c : 2 ≤ S.card) (q : k+1 ≤ S.card) :
    (shuffle S).E (fun σ => moment S (atSize (k+1)) σ y) =
      (((S.card:ℝ) - (k+1)) * Z S y + k * T S y ^ 2) / (S.card * (S.card-1:ℝ)) := by
  let a := (k:ℝ) / (S.card * (S.card-1:ℝ))
  let b := ((S.card:ℝ)-(k+1)) / (S.card * (S.card-1:ℝ))
  have e : a*T S y^2 + b*Z S y =
      (((S.card:ℝ) - (k+1)) * Z S y + k * T S y ^ 2) / (S.card * (S.card-1:ℝ)) := by
    unfold a b
    ring
  rw [mean_moment,← e,← quad_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  unfold atSize
  by_cases d : i = j
  · subst j
    rw [joint_diag hi q,ind_true rfl,mul_one]
    have p : (0:ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
    have u : (0:ℝ) < S.card-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < S.card))
    unfold a b
    field_simp
    ring
  rw [joint_off hi hj d q,ind_false d,mul_zero,add_zero]

theorem split_moment (h : σ ∈ choices id S) (w : ℕ → ℝ) (y : I → ℝ) :
    moment S w σ y = ∑ k ∈ range S.card, w (k+1) * moment S (atSize (k+1)) σ y := by
  simp only [moment,mul_sum]
  rw [sum_comm (s := range S.card)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let n := (orbitIn univ σ i).card
  have a : 0 < n := card_pos.mpr ⟨_,self_mem _ (mem_univ _)⟩
  have b : n ≤ S.card := card_le_card (orbit_subset h hi)
  change w n * _ * _ = ∑ k ∈ range S.card, w (k+1) * (atSize (k+1) n * _ * _)
  rw [sum_eq_single_of_mem (n-1) (mem_range.mpr (by omega))]
  · rw [Nat.sub_add_cancel a,atSize,ind_true rfl,one_mul,mul_assoc]
  intro k _ d
  rw [atSize,ind_false (by omega : n ≠ k+1),zero_mul,zero_mul,mul_zero]

def mixZ (m : ℕ) (w : ℕ → ℝ) :=
  ∑ k ∈ range m, w (k+1) * (((m:ℝ)-(k+1)) / (m*(m-1:ℝ)))

def mixT (m : ℕ) (w : ℕ → ℝ) :=
  ∑ k ∈ range m, w (k+1) * ((k:ℝ) / (m*(m-1:ℝ)))

theorem weight_mean (S : Finset I) (w : ℕ → ℝ) (y : I → ℝ) (c : 2 ≤ S.card) :
    (shuffle S).E (fun σ => moment S w σ y) =
      mixZ S.card w * Z S y + mixT S.card w * T S y ^ 2 := by
  have e : (shuffle S).E (fun σ => moment S w σ y) =
      (shuffle S).E (fun σ => ∑ k ∈ range S.card, w (k+1) * moment S (atSize (k+1)) σ y) := by
    rw [order_mean,order_mean]
    exact congrArg (· / _) (sum_congr rfl fun _ h => split_moment h w y)
  simp only [e,Law.sum,Law.const_mul,mixZ,mixT,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [by_size S y c (mem_range.mp hk)]
  ring

end Marks

end PD3
