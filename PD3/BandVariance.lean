module

public import PD3.BandTails
public import PD3.ConductVoid

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Wind
variable {X : Type} [Fintype X] [DecidableEq X] {π : Equiv.Perm X}
  {p t c : ℝ} {C D P W : Finset X} {f : Finset X → ℝ}

def voidProb (p : ℝ) (C : Finset X) := (1-p)^C.card
def voidSum (π : Equiv.Perm X) (f : Finset X → ℝ) (P : Finset X) :=
  ∑ C ∈ internal π ∅, ind (Disjoint C P) * f C

theorem voidRead (π : Equiv.Perm X) (g : X → ℝ) (P : Finset X) :
    (∑ x ∈ dead π P, g x) = voidSum π (fun C => ∑ x ∈ C, g x) P := by
  rw [← internal_sum,internal_void,sum_filter,voidSum]
  simp [ind,ite_mul]

theorem void_pair (h : p ∈ Set.Icc 0 1) (u : C ∈ internal π ∅) (v : D ∈ internal π ∅) :
    ((chooseSet X p).E fun P => ind (Disjoint C P) * ind (Disjoint D P)) =
      voidProb p C * voidProb p D + if D = C then voidProb p C * (1-voidProb p C) else 0 := by
  simp_rw [← ind_and,← disjoint_union_left]
  rw [← Law.prob,choose_void h.1 h.2]
  split
  next e =>
    subst D
    rw [union_idempotent]
    unfold voidProb
    ring
  next e =>
    have d : Disjoint C D := disjoint_left.mpr fun x a b =>
      e ((one_cycle ((internal_iff.mp v).1 b)).unique ⟨v,b⟩ ⟨u,a⟩)
    rw [card_union_of_disjoint d,pow_add,add_zero]
    rfl

def moment (π : Equiv.Perm X) (p : ℝ) (f : Finset X → ℝ) :=
  (chooseSet X p).E fun P => (voidSum π f P)^2

theorem moment_formula (π : Equiv.Perm X) (h : p ∈ Set.Icc 0 1) (f : Finset X → ℝ) :
    moment π p f = (∑ C ∈ internal π ∅, voidProb p C * f C)^2 +
      ∑ C ∈ internal π ∅, voidProb p C * (1-voidProb p C) * (f C)^2 := by
  unfold moment voidSum
  simp only [_root_.sq,sum_mul_sum,Law.sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun C u => ?_
  have j (D : Finset X) (v : D ∈ internal π ∅) :
      ((chooseSet X p).E fun P =>
        ind (Disjoint C P) * f C * (ind (Disjoint D P) * f D)) =
        voidProb p C * f C * (voidProb p D * f D) +
        if D = C then voidProb p C * (1-voidProb p C) * (f C * f C) else 0 := by
    simp_rw [mul_mul_mul_comm (ind (Disjoint C _)) (f C)]
    rw [Law.mul_const,void_pair h u v]
    split_ifs with z
    · subst D; ring
    ring
  rw [sum_congr rfl j,sum_add_distrib,sum_ite_eq' _ C,ite_eq_left u]


omit [Fintype X] in
theorem each_hit (W C : Finset X) :
    ind (¬Disjoint C W) ≤ ∑ x ∈ W, ind (x ∈ C) := by
  by_cases h : Disjoint C W
  · rw [ind_false (not_not.mpr h)]
    exact sum_nonneg fun _ _ => (ind_mem _).1
  obtain ⟨x,u,v⟩ := not_disjoint_iff.mp h
  exact (ind_mono (fun _ => u)).trans (single_le_sum (f := fun y => ind (y ∈ C))
    (fun _ _ => (ind_mem _).1) v)

theorem count_hit (π : Equiv.Perm X) (W : Finset X) :
    (∑ C ∈ internal π ∅, ind (¬Disjoint C W)^2) ≤ W.card := by
  have h (C : Finset X) : ind (¬Disjoint C W)^2 ≤ ∑ x ∈ W, ind (x ∈ C) := by
    refine le_trans ?_ (each_hit W C)
    rw [_root_.sq]
    exact mul_le_of_le_one_right (ind_mem _).1 (ind_mem _).2
  refine (sum_le_sum (s := internal π ∅) (fun C _ => h C)).trans ?_
  rw [sum_comm]
  have b (x : X) : ∑ C ∈ internal π ∅, ind (x ∈ C) = 1 := by
    have w : x ∈ dead π ∅ := by rw [no_pins]; exact mem_univ _
    obtain ⟨C,⟨c,t⟩,u⟩ := one_cycle w
    rw [sum_eq_single_of_mem C c,ind_true t]
    exact fun D d n => ind_false (fun e => n (u D ⟨d,e⟩))
  simp [b]

theorem void_loss (π : Equiv.Perm X) (f : Finset X → ℝ) (W P : Finset X) :
    (voidSum π f P - voidSum π f (W ∪ P))^2 ≤ (W.card:ℝ) *
      ∑ C ∈ internal π ∅, ind (¬Disjoint C W) * (ind (Disjoint C P) * (f C)^2) := by
  let a (C : Finset X) := ind (¬Disjoint C W)
  let b (C : Finset X) := a C * (ind (Disjoint C P) * f C)
  have z (C : Finset X) : ind (Disjoint C P) * f C - ind (Disjoint C (W ∪ P)) * f C =
      a C * b C := by
    by_cases h : Disjoint C W <;> simp [a,b,h]
  have q (C : Finset X) : b C ^ 2 = a C * (ind (Disjoint C P) * (f C)^2) := by
    by_cases h : Disjoint C W <;> by_cases j : Disjoint C P <;> simp [a,b,h,j]
  unfold voidSum
  rw [← sum_sub_distrib]
  simp_rw [z]
  apply (sum_mul_sq_le_sq_mul_sq _ a b).trans
  apply (mul_le_mul_of_nonneg_right (count_hit π W) (sum_nonneg fun C _ => sq_nonneg (b C))).trans_eq
  simp_rw [q]
  rfl



theorem one_shift (π : Equiv.Perm X) (h : p ∈ Set.Icc 0 1) (W : Finset X) (f : Finset X → ℝ) :
    moment π p f ≤ 2 * ((chooseSet X p).E fun P => (voidSum π f (W ∪ P))^2) +
      2 * (W.card:ℝ) * ∑ C ∈ internal π ∅,
        ind (¬Disjoint C W) * (voidProb p C * (f C)^2) := by
  have u (P : Finset X) :
      (voidSum π f P)^2 ≤ 2*(voidSum π f (W ∪ P))^2 +
        2*(W.card:ℝ) * ∑ C ∈ internal π ∅,
        ind (¬Disjoint C W) * (ind (Disjoint C P) * (f C)^2) := by
    rw [mul_assoc (2:ℝ) (W.card:ℝ)]
    have v : ∀ x y : ℝ, x^2 ≤ 2*y^2 + 2*(x-y)^2 := by
      intro x y; linarith [sq_nonneg (x-2*y)]
    exact (v _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (void_loss π f W P)
      (by norm_num)))
  refine ((chooseSet X p).mono u).trans_eq ?_
  have q (C : Finset X) : ((chooseSet X p).E fun P => ind (Disjoint C P)) = voidProb p C :=
    choose_void h.1 h.2 C
  simp only [Law.add,Law.const_mul,Law.sum,Law.mul_const,q]


end CurrentBand
end Gap

end PD3
