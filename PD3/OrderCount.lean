module

public import PD3.OrderEnergy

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

theorem own_orbit (i : I) (σ : Equiv.Perm I) :
    labels id σ i = orbitIn univ σ i := by
  rw [labels,image_id]
  rfl

theorem orbit_subset (b : σ ∈ choices id S) (a : i ∈ S) : orbitIn univ σ i ⊆ S := by
  rw [← own_orbit]
  exact labels_sub (choices_mem.mp b) (by rwa [pile_id])

theorem orbit_pick (b : σ ∈ choices id S) (a : i ∈ A) (h : A ⊆ S) :
    orbitIn univ σ i = A ↔ Ewens.One σ A := by
  have u : i ∈ pile id S := by rw [pile_id]; exact h a
  rw [← own_orbit]
  constructor
  · intro d
    simpa only [pile_id,d] using one_labels (choices_mem.mp b) u
  exact fun o => labels_eq (f := id) surjective_id (by rwa [pile_id]) (by rwa [pile_id])

theorem cycle_count (a : i ∈ A) (h : A ⊆ S) (b : A.card = k+1) :
    ((choices id S).filter (fun σ : Equiv.Perm I => orbitIn univ σ i = A)).card =
      factorial k * factorial (S.card - (k+1)) := by
  have m : (choices id S).filter (fun σ : Equiv.Perm I => orbitIn univ σ i = A) = picks id S A := by
    rw [picks]
    apply filter_congr
    intro σ p
    rw [pile_id,orbit_pick p a h]
  rw [m,count_split id h,pile_id,choices_id,card_sdiff_of_subset h,b]
  have t := weight_eq A
  have n : A ≠ ∅ := nonempty_iff_ne_empty.mp ⟨i,a⟩
  rw [weight,ite_eq_right n,add_zero,b,Nat.factorial_succ] at t
  rw [Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) t]

omit [Fintype I] in
theorem cohort_card (h : P ⊆ S) (t : ℕ) (p : P.card ≤ t) :
    ((S.powersetCard t).filter (fun A => P ⊆ A)).card =
      choose (S.card-P.card) (t-P.card) := by
  rw [← card_sdiff_of_subset h,← card_powersetCard]
  refine card_bij (fun A _ => A \ P) ?_ ?_ ?_
  · intro A a
    obtain ⟨m,u⟩ := mem_filter.mp a
    obtain ⟨z,e⟩ := mem_powersetCard.mp m
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff z (Subset.refl P),by
      rw [card_sdiff_of_subset u,e]⟩
  · intro A a B b v
    have y := (mem_filter.mp a).2
    have z := (mem_filter.mp b).2
    exact (sdiff_union_of_subset y).symm.trans
      ((congrArg (· ∪ P) v).trans (sdiff_union_of_subset z))
  intro A a
  obtain ⟨m,c⟩ := mem_powersetCard.mp a
  have z : Disjoint A P := disjoint_left.mpr fun _ v => (mem_sdiff.mp (m v)).2
  refine ⟨A ∪ P,mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨union_subset (m.trans sdiff_subset) h,by rw [card_union_of_disjoint z,c]; omega⟩,
    subset_union_right⟩,?_⟩
  exact union_sdiff_cancel_right z

theorem joint_count (a : i ∈ P) (h : P ⊆ S) (p : P.card ≤ k+1) :
    ((choices id S).filter (fun σ : Equiv.Perm I => (orbitIn univ σ i).card = k+1 ∧
      P ⊆ orbitIn univ σ i)).card =
      choose (S.card-P.card) (k+1-P.card) * (factorial k * factorial (S.card-(k+1))) := by
  let U := (S.powersetCard (k+1)).filter (fun A => P ⊆ A)
  have u (σ : Equiv.Perm I) (d : σ ∈ choices id S) :
      (orbitIn univ σ i ∈ U) ↔ (orbitIn univ σ i).card = k+1 ∧ P ⊆ orbitIn univ σ i := by
    simp only [U,mem_filter,mem_powersetCard,orbit_subset d (h a),true_and]
  rw [← cohort_card h _ p]
  calc
    _ = ∑ σ ∈ choices id S, ∑ A ∈ U, if orbitIn univ σ i = A then 1 else 0 := by
      rw [← Nat.cast_id (((choices id S).filter (fun σ : Equiv.Perm I =>
        (orbitIn univ σ i).card = k+1 ∧ P ⊆ orbitIn univ σ i)).card),← sum_boole]
      refine sum_congr rfl fun σ d => ?_
      simp [u σ d]
    _ = _ := by
      rw [sum_comm]
      have l (A) (ha : A ∈ U) :
          (∑ σ ∈ choices id S, if orbitIn univ σ i = A then 1 else 0 : ℕ) =
            factorial k * factorial (S.card-(k+1)) := by
        obtain ⟨m,e⟩ := mem_filter.mp ha
        obtain ⟨q,b⟩ := mem_powersetCard.mp m
        simpa only [sum_boole,Nat.cast_id] using cycle_count (e a) q b
      rw [sum_congr rfl l,sum_const,smul_eq_mul]

theorem joint_prob (a : i ∈ P) (h : P ⊆ S) (p : P.card ≤ k+1) :
    (shuffle S).E (fun σ =>
      ind ((orbitIn univ σ i).card = k+1 ∧ P ⊆ orbitIn univ σ i)) =
      (choose (S.card-P.card) (k+1-P.card):ℝ) *
        (factorial k * (factorial (S.card-(k+1)):ℝ)) / factorial S.card := by
  rw [order_mean]
  congr 1
  rw [← Nat.cast_mul,← Nat.cast_mul,← joint_count a h p]
  let B (σ : Equiv.Perm I) := (orbitIn univ σ i).card = k+1 ∧ P ⊆ orbitIn univ σ i
  have u : ((#((choices id S).filter B)):ℝ) =
      ∑ _ ∈ (choices id S).filter B, (1:ℝ) := by simp
  rw [u,sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  by_cases d : B σ
  · exact (ind_true d).trans (ite_eq_left d).symm
  exact (ind_false d).trans (ite_eq_right d).symm

theorem joint_diag (a : i ∈ S) (q : k+1 ≤ S.card) :
    (shuffle S).E (fun σ => ind ((orbitIn univ σ i).card = k+1) * kernel σ i i) =
      1 / S.card := by
  have t := joint_prob (mem_singleton_self i) (singleton_subset_iff.mpr a)
    (show ({i} : Finset I).card ≤ k+1 by simp)
  have y (σ : Equiv.Perm I) : kernel σ i i = 1 := ind_true ⟨0,rfl⟩
  simp only [singleton_subset_iff,self_mem _ (mem_univ _),and_true,card_singleton,
    Nat.add_sub_cancel] at t
  simp only [y,mul_one,t]
  have v : S.card-1-k = S.card-(k+1) := by omega
  have e := Nat.choose_mul_factorial_mul_factorial (show k ≤ S.card-1 by omega)
  rw [v] at e
  have d : (S.card:ℝ) ≠ 0 := by
    have : 0 < S.card := by omega
    positivity
  have f : (factorial S.card:ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff f d,one_mul]
  norm_cast
  rw [← mul_assoc,e,mul_comm]
  have u := Nat.factorial_succ (S.card-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ S.card)] at u
  exact u.symm

end Marks

end PD3
