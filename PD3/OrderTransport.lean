module

public import PD3.AdaptiveSwap
public import Mathlib.GroupTheory.Perm.Support

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {π τ : Equiv.Perm X} {x : I → X} {σ : Equiv.Perm I} {i j : I} {r k l : ℕ}
variable {ε L : ℝ} {μ : Law (Equiv.Perm X)}
  {F : Equiv.Perm X → Equiv.Perm I → ℝ} {W : Equiv.Perm X → ℝ}

open Equiv.Perm

theorem strip_swap (S : Finset I) (q : σ.support ≤ S) (c : σ.support.card ≤ k+1) :
    ∃ (p : Option (I × I)) (ρ : Equiv.Perm I), Legal S p ∧ ρ.support ≤ S ∧
      ρ.support.card ≤ k ∧ updateOrder p * ρ = σ := by
  by_cases b : σ.support = ∅
  · exact ⟨none,σ,by simp [Legal],q,by simp [b],one_mul _⟩
  obtain ⟨i,m⟩ := nonempty_iff_ne_empty.mpr b
  let ρ := Equiv.swap i (σ i) * σ
  have g : ρ.support ⊆ σ.support.erase i := fun a h =>
    let t := mem_support_swap_mul_imp_mem_support_ne h
    mem_erase.mpr ⟨t.2,t.1⟩
  refine ⟨some (i,σ i),ρ,?_,g.trans ((erase_subset ..).trans q),
    (card_le_card g).trans ?_,?_⟩
  · rintro a b h
    cases h
    exact ⟨(mem_support.mp m).symm,q m,q (apply_mem_support.mpr m)⟩
  · rw [card_erase_of_mem m]; omega
  · change Equiv.swap i (σ i) * ρ = σ
    ext; simp [ρ]

theorem telescope_swaps (h : Pulse.Exchange μ r ε) (hL : 0 ≤ L)
    (b : ∀ π σ, |F π σ| ≤ L) (u : ∀ π, 0 ≤ W π) (w : Changes x r F W)
    (R : Finset I → Equiv.Perm I) (q : ∀ S, (R S).support ≤ S)
    (c : ∀ S, (R S).support.card ≤ k) :
    |μ.E (visible x r F R) - μ.E (visible x r F 1)| ≤
      k * ((Fintype.card I:ℝ)^2 * localCost μ r ε L x W) := by
  induction k generalizing R with
  | zero =>
    have f : R = 1 := funext fun S => support_eq_empty_iff.mp
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero (c S)))
    simp [f]
  | succ k ih =>
    choose P Q p v t o using fun S => strip_swap S (q S) (c S)
    have m := adaptive_swap h hL b u w p Q
    rw [show (fun S => updateOrder (P S) * Q S) = R from funext o] at m
    calc
      _ ≤ _ := abs_sub_le _ (μ.E (visible x r F Q)) _
      _ ≤ _ := (add_le_add m (ih Q v t)).trans_eq (by push_cast; ring)

theorem fixed_order (h : Pulse.Exchange μ r ε) (hL : 0 ≤ L)
    (b : ∀ π σ, |F π σ| ≤ L) (u : ∀ π, 0 ≤ W π) (w : Changes x r F W)
    (R : Finset I → Equiv.Perm I) (q : ∀ S, (R S).support ≤ S) :
    |μ.E (visible x r F R) - μ.E (visible x r F 1)| ≤
      (Fintype.card I:ℝ)^3 * localCost μ r ε L x W :=
  (telescope_swaps h hL b u w R q (fun _ => card_le_univ _)).trans_eq (by ring)

/-- Uniform reordering on the active set, fixing the other labels. -/
def shuffle (S : Finset I) : Law (Equiv.Perm I) :=
  (uniform (Equiv.Perm S)).image (ofSubtype (p := (· ∈ S)))

def inside (S : Finset I) (σ : Equiv.Perm I) := if σ.support ≤ S then σ else 1

theorem inside_support (S : Finset I) (σ : Equiv.Perm I) :
    (inside S σ).support ≤ S := by
  unfold inside
  split
  · assumption
  simp

theorem shuffle_left (S : Finset I) (h : σ.support ≤ S) (f : Equiv.Perm I → ℝ) :
    (shuffle S).E (fun γ => f (σ * inside S γ)) = (shuffle S).E f := by
  let τ := σ.subtypePerm (isInvariant_of_support_le h)
  have e : ofSubtype τ = σ := ofSubtype_subtypePerm _ (fun _ m => h (mem_support.mpr m))
  rw [shuffle,Law.image_E,Law.image_E,uniform_E,uniform_E]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro γ
  have a : (ofSubtype γ).support ≤ S := fun x t => ((mem_support_ofSubtype x γ).mp t).choose
  change f (σ * inside S (ofSubtype γ)) = f (ofSubtype (τ * γ))
  rw [inside,ite_eq_left a,map_mul,e]

theorem clean_support (t : Clean π x r) : (order π x).support ≤ roster π x r :=
  fun i m => by by_contra g; exact mem_support.mp m (t.2 i g)

theorem mean_visible (x : I → X) (π : Equiv.Perm X) (r : ℕ)
    (F : Equiv.Perm X → Equiv.Perm I → ℝ) :
    (joint (shuffle (I := I))).E
      (fun R => visible x r F (fun S => inside S (R S)) π) =
      ind (Clean π x r) * (shuffle (roster π x r)).E (F π) := by
  by_cases p : Clean π x r
  · rw [← shuffle_left _ (clean_support p)]
    unfold visible
    rw [Law.const_mul]
    congr 1
    exact joint_eval _ (roster π x r) (fun γ => F π (order π x * inside _ γ))
  simp [visible,p]

/-- Simultaneous averaging over the possible label sets, without a factor
for the number of subsets or for the number of orderings. -/
theorem shuffle_mean (h : Pulse.Exchange μ r ε) (hL : 0 ≤ L)
    (b : ∀ π σ, |F π σ| ≤ L) (u : ∀ π, 0 ≤ W π) (w : Changes x r F W) :
    |μ.E (fun π => ind (Clean π x r) * (shuffle (roster π x r)).E (F π)) -
      μ.E (fun π => ind (Clean π x r) * F π (order π x))| ≤
      (Fintype.card I:ℝ)^3 * localCost μ r ε L x W := by
  have a := abs_mean (joint (shuffle (I := I))) (fun R =>
    fixed_order h hL b u w (fun S => inside S (R S)) (fun S => inside_support ..))
  rw [Law.sub,Law.swap,Law.const,Law.const] at a
  have eq : visible x r F 1 = fun π => ind (Clean π x r) * F π (order π x) := by
    ext π; simp [visible]
  simp only [mean_visible,eq] at a
  exact a

end Marks

end PD3
