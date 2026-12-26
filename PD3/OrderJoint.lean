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
open Nat (factorial choose)
variable {I : Type} [Fintype I] [DecidableEq I] {i j a b : I} {S A : Finset I}
  {σ : Equiv.Perm I} {k t : ℕ} {P : Finset I}

theorem choose_prefix (n t : ℕ) :
    ∑ k ∈ range n, k.choose t = n.choose (t+1) := by
  induction n with
  | zero => simp
  | succ n h => rw [sum_range_succ,h,Nat.choose_succ_succ,add_comm]

theorem joint_coefficient {n : ℕ} (x : t ≤ k) (y : k < n) :
    Nat.choose (n-(t+1)) (k+1-(t+1)) * (factorial k * factorial (n-(k+1))) =
      Nat.choose k t * (factorial t * factorial (n-(t+1))) := by
  rw [show k+1-(t+1) = k-t by omega]
  have a := Nat.choose_mul_factorial_mul_factorial (by omega : k-t ≤ n-(t+1))
  rw [show n-(t+1)-(k-t) = n-(k+1) by omega] at a
  have b := Nat.choose_mul_factorial_mul_factorial x
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (k-t))
  calc
    _ = factorial k * (Nat.choose (n-(t+1)) (k-t) * factorial (k-t) * factorial (n-(k+1))) := by ring
    _ = (Nat.choose k t * factorial t * factorial (k-t)) * factorial (n-(t+1)) := by rw [a,b]
    _ = _ := by ring

theorem joint_piece (p : i ∈ P) (h : P ⊆ S) (e : P.card = t+1) (y : k < S.card) :
    ((choices id S).filter (fun σ : Equiv.Perm I =>
      (orbitIn univ σ i).card = k+1 ∧ P ⊆ orbitIn univ σ i)).card =
    Nat.choose k t * (factorial t * factorial (S.card-(t+1))) := by
  by_cases x : t ≤ k
  · rw [joint_count p h (show P.card ≤ k+1 by omega),e,joint_coefficient x y]
  have u (σ : Equiv.Perm I) : ¬((orbitIn univ σ i).card = k+1 ∧ P ⊆ orbitIn univ σ i) := by
    intro v; have := card_le_card v.2; omega
  simp [u,Nat.choose_eq_zero_of_lt (lt_of_not_ge x)]


theorem joint_all_count (p : i ∈ P) (h : P ⊆ S) (e : P.card = t+1) :
    ((choices id S).filter (fun σ : Equiv.Perm I => P ⊆ orbitIn univ σ i)).card =
      S.card.choose (t+1) * (factorial t * factorial (S.card-(t+1))) := by
  let g (σ : Equiv.Perm I) := (orbitIn univ σ i).card - 1
  have u : Set.MapsTo g
      ↑((choices id S).filter (fun σ : Equiv.Perm I => P ⊆ orbitIn univ σ i)) ↑(range S.card) := by
    intro σ hm
    obtain ⟨y,z⟩ := mem_filter.mp hm
    have := card_le_card (orbit_subset y (h p))
    have := card_le_card z
    exact mem_range.mpr (by unfold g; omega)
  rw [card_eq_sum_card_fiberwise u,← choose_prefix,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [← joint_piece p h e (mem_range.mp hk),filter_filter]
  congr 1
  refine filter_congr fun σ _ => ?_
  have a := card_pos.mpr (show (orbitIn univ σ i).Nonempty from ⟨i,self_mem _ (mem_univ _)⟩)
  rw [and_comm,show g σ = k ↔ (orbitIn univ σ i).card = k+1 by unfold g; omega]

theorem joint_all (p : i ∈ P) (h : P ⊆ S) :
    (shuffle S).E (fun σ => ind (P ⊆ orbitIn univ σ i)) = 1 / (P.card:ℝ) := by
  have d := card_pos.mpr (show P.Nonempty from ⟨i,p⟩)
  obtain ⟨t,e⟩ := Nat.exists_eq_succ_of_ne_zero d.ne'
  change P.card = t+1 at e
  have u := joint_all_count p h e
  rw [order_mean]
  have z : (∑ σ ∈ choices id S, ind (P ⊆ orbitIn univ σ i)) =
      (((choices id S).filter (fun σ : Equiv.Perm I => P ⊆ orbitIn univ σ i)).card:ℝ) := by
    let B (σ : Equiv.Perm I) := P ⊆ orbitIn univ σ i
    have v : ((#((choices id S).filter B)):ℝ) =
        ∑ _ ∈ (choices id S).filter B, (1:ℝ) := by simp
    rw [v,sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    by_cases b : B σ
    · exact (ind_true b).trans (ite_eq_left b).symm
    exact (ind_false b).trans (ite_eq_right b).symm
  rw [z,u,div_eq_div_iff (by positivity) (by positivity),one_mul]
  norm_cast
  have q : t+1 ≤ S.card := e ▸ card_le_card h
  rw [e,← Nat.choose_mul_factorial_mul_factorial q,Nat.factorial_succ]
  ring

end Marks

end PD3
