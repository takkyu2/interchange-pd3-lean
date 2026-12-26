module

public import PD3.CompressPins

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current
variable {S : Type} [DecidableEq S] [Fintype S]
  {π : Equiv.Perm S} {P Q U : Finset S} {x : S} (f : S → ℝ)

def arcSquares (π : Equiv.Perm S) (P : Finset S) (f : S → ℝ) :=
  ∑ x ∈ P, tailFlow π P f x ^ 2

def cycleSquares (π : Equiv.Perm S) (P : Finset S) (f : S → ℝ) :=
  ∑ U ∈ internal π P, (∑ y ∈ U, f y)^2

def scatter (π : Equiv.Perm S) (P : Finset S) (f : S → ℝ) :=
  cycleSquares π P f + arcSquares π P f

theorem scatter_nonneg (π : Equiv.Perm S) (P : Finset S) : 0 ≤ scatter π P f := by
  unfold scatter cycleSquares arcSquares
  positivity

variable {a : ℝ}

theorem compress_arcs (π : Equiv.Perm S) (sub : P ⊆ Q) (b : ((Q \ P).card:ℝ)+1 ≤ a) :
    arcSquares π P f ≤ a * ∑ y ∈ (dead π P)ᶜ, (retained π Q f y)^2 := by
  rw [← tail_partition,mul_sum]
  refine sum_le_sum fun x hx => ?_
  have i : inputs π P x ∩ Q ⊆ insert x (Q \ P) := by
    intro z hz
    obtain ⟨v,k⟩ := mem_inter.mp hz
    by_cases m : z ∈ P
    · exact mem_insert.mpr (Or.inl (input_root v m))
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨k,m⟩)
  have c : ((inputs π P x ∩ Q).card:ℝ) ≤ a := by
    refine le_trans ?_ b
    exact_mod_cast (card_le_card i).trans (card_insert_le ..)
  have e := compress_tail f sub (pin_live π hx)
  rw [show shiftAt π Q f x = 0 from ite_eq_left (sub hx),sub_zero] at e
  rw [← e,Parts.flow π hx,Parts.flow π hx]
  exact retained_cauchy f π c

theorem compress_loops (π : Equiv.Perm S) (b : ((Q \ P).card:ℝ)+1 ≤ a) :
    cycleSquares π P f ≤ cycleSquares π Q f +
      a * ∑ y ∈ dead π P, (retained π Q f y)^2 := by
  have p := (show (1:ℝ) ≤ a by linarith only [b,Nat.cast_nonneg (α := ℝ) (Q \ P).card])
  have m : (internal π P).filter (fun U => U ∈ internal π Q) ⊆ internal π Q :=
    fun _ h => (mem_filter.mp h).2
  refine le_trans ?_ (add_le_add
    (sum_le_sum_of_subset_of_nonneg m (f := fun U => (∑ y ∈ U, f y)^2)
      (fun _ _ _ => sq_nonneg _)) le_rfl)
  rw [sum_filter,← internal_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun U h => ?_
  by_cases z : U ∈ internal π Q
  · rw [ite_eq_left z]
    exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans p) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [ite_eq_right z,zero_add]
  obtain ⟨v,w⟩ := internal_iff.mp h
  rw [compress_cycle f w (fun r => z (internal_iff.mpr ⟨r,w⟩))]
  have i : U ∩ Q ⊆ Q \ P := by
    intro x hx
    obtain ⟨r,t⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨t,disjoint_right.mp (dead_disjoint _ _) (v r)⟩
  exact retained_cauchy f π ((Nat.cast_le.mpr (card_le_card i)).trans (by linarith only [b]))

end Current

end PD3
