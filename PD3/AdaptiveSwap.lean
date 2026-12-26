module

public import PD3.LayerExchange
public import PD3.Roster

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

/-- The test may inspect the original configuration and a hypothetical
ordering. Only the perturbation at *fixed* ordering needs to be small. -/
def Changes (x : I → X) (r : ℕ) (F : Equiv.Perm X → Equiv.Perm I → ℝ)
    (W : Equiv.Perm X → ℝ) :=
  ∀ π, ¬defect π x r → ∀ i j, i ≠ j → i ∈ roster π x r → j ∈ roster π x r →
    ∀ τ k l, k < r → l < r → Cut π τ (pins x) (x i) (x j) k l →
      ∀ σ, |F τ σ - F π σ| ≤ W π

def localCost (μ : Law (Equiv.Perm X)) (r : ℕ) (ε L : ℝ) (x : I → X)
    (W : Equiv.Perm X → ℝ) :=
  6*L*(μ.prob (fun π => defect π x r) + ε) + 2*μ.E W

def visible (x : I → X) (r : ℕ) (F : Equiv.Perm X → Equiv.Perm I → ℝ)
    (R : Finset I → Equiv.Perm I) (π : Equiv.Perm X) :=
  ind (Clean π x r) * F π (order π x * R (roster π x r))

def updateOrder (p : Option (I × I)) : Equiv.Perm I :=
  match p with
  | none => 1
  | some (a,b) => Equiv.swap a b

def Legal (S : Finset I) (p : Option (I × I)) :=
  ∀ a b, p = some (a,b) → a ≠ b ∧ a ∈ S ∧ b ∈ S

def selected (x : I → X) (r : ℕ) (P : Finset I → Option (I × I))
    (a b : I) (π : Equiv.Perm X) :=
  Clean π x r ∧ P (roster π x r) = some (a,b)

def marginal (x : I → X) (r : ℕ) (P : Finset I → Option (I × I))
    (R : Finset I → Equiv.Perm I) (F : Equiv.Perm X → Equiv.Perm I → ℝ)
    (a b : I) (π : Equiv.Perm X) :=
  ind (selected x r P a b π) * (F π (order π x * Equiv.swap a b * R (roster π x r)) -
    F π (order π x * R (roster π x r)))

theorem one_swap (h : Pulse.Exchange μ r ε) (hL : 0 ≤ L) (b : ∀ π σ, |F π σ| ≤ L)
    (u : ∀ π, 0 ≤ W π) (w : Changes x r F W)
    {P : Finset I → Option (I × I)} (p : ∀ S, Legal S (P S))
    (R : Finset I → Equiv.Perm I) (i j : I) :
    |μ.E (marginal x r P R F i j)| ≤ localCost μ r ε L x W := by
  have g : 0 ≤ 2*L := by positivity
  have z := h.approx (selected x r P i j) (x i) (x j) (fun π t =>
      let d := p _ i j t.2
      label_pair t.1.1 d.1 d.2.1 d.2.2)
    (marginal x r P R F i j) (fun π => 2 * W π) g
  rw [Law.const_mul] at z
  unfold localCost
  rw [show (6:ℝ)*L = 3*(2*L) by ring]
  refine z ?_ (fun π => mul_nonneg (by norm_num) (u π)) ?_ _ ?_
  · intro π
    unfold marginal
    rw [abs_mul,abs_of_nonneg (ind_mem _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ind_mem _).2).trans
      ((abs_sub ..).trans ((add_le_add (b ..) (b ..)).trans_eq (two_mul L).symm))
  · intro π t
    rw [marginal,ind_false t,zero_mul]
  intro π t n τ k l a c f
  obtain ⟨d,m,v⟩ := p _ i j t.2
  obtain ⟨cut,q,o,cl⟩ := rewire_good n d m v a c f
  have sel : selected x r P i j τ := ⟨cl,by rw [o,t.2]⟩
  refine ⟨sel,?_⟩
  have z₁ := w π n i j d m v τ k l a c cut
  have eq : order π x * Equiv.swap i j * Equiv.swap i j = order π x := by
    ext; simp
  rw [marginal,marginal,ind_true sel,ind_true t,one_mul,one_mul,q,eq,o]
  generalize order π x * Equiv.swap i j * R (roster π x r) = σ
  generalize order π x * R (roster π x r) = β
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (z₁ σ)).1,(abs_le.mp (z₁ σ)).2,
    (abs_le.mp (z₁ β)).1,(abs_le.mp (z₁ β)).2]

theorem adaptive_swap (h : Pulse.Exchange μ r ε) (hL : 0 ≤ L)
    (b : ∀ π σ, |F π σ| ≤ L) (u : ∀ π, 0 ≤ W π) (w : Changes x r F W)
    {P : Finset I → Option (I × I)} (p : ∀ S, Legal S (P S))
    (R : Finset I → Equiv.Perm I) :
    |μ.E (visible x r F (fun S => updateOrder (P S) * R S)) -
        μ.E (visible x r F R)| ≤
      (Fintype.card I:ℝ)^2 * localCost μ r ε L x W := by
  let D (a : I × I) := marginal x r P R F a.1 a.2
  have eq (π : Equiv.Perm X) :
      visible x r F (fun S => updateOrder (P S) * R S) π - visible x r F R π =
        ∑ a, D a π := by
    cases q : P (roster π x r) with
    | none => simp [visible,q,updateOrder,D,marginal,selected]
    | some v =>
      obtain ⟨i,j⟩ := v
      rw [sum_eq_single (i,j)]
      · simp [visible,q,updateOrder,D,marginal,selected,← mul_assoc,mul_sub]
      · rintro ⟨a,c⟩ _ ne
        have d : (i,j) ≠ (a,c) := Ne.symm ne
        rw [show D (a,c) = marginal x r P R F a c from rfl,marginal,
          ind_false (show ¬selected x r P a c π from fun y =>
            d (Option.some.inj (q.symm.trans y.2))),zero_mul]
      simp
  rw [← Law.sub]
  simp only [eq]
  rw [Law.sum]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun a _ =>
    one_swap h hL b u w p R a.1 a.2).trans_eq ?_)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,pow_two]

end Marks

end PD3
