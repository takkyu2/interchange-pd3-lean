module

public import PD3.PoolWindow

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Pool

open Toth34 Toth34.Readers
variable {Ω A B C : Type} [Fintype Ω] (P : Law Ω) {F : Ω → A} {G : Ω → B}
  {H : Ω → C} {f g : Ω → ℝ} {x y : Ω} {a b t : ℝ}

variable {Ψ : Type} [Fintype Ψ] (Q : Law Ψ)

def half : Law (Ω ⊕ Ψ) where
  mass := Sum.elim (fun x => P.mass x/2) (fun y => Q.mass y/2)
  nonneg := fun m => by cases m <;> exact div_nonneg (Law.nonneg ..) (by norm_num)
  norm := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,div_eq_mul_inv,← sum_mul,Law.norm]
    norm_num

def sign : Ω ⊕ Ψ → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

theorem half_E (f : Ω ⊕ Ψ → ℝ) :
    (half P Q).E f =
      (P.E (fun x => f (.inl x)) + Q.E (fun y => f (.inr y)))/2 := by
  simp only [half,Law.E,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,div_eq_mul_inv,
    add_mul,sum_mul]
  exact congrArg₂ (·+·) (sum_congr rfl fun _ _ => by ring)
    (sum_congr rfl fun _ _ => by ring)

theorem half_signed (f : Ω ⊕ Ψ → ℝ) :
    (half P Q).E (fun x => sign x * f x) =
      (P.E (fun x => f (.inl x)) - Q.E (fun y => f (.inr y)))/2 := by
  simp [half_E,sign,sub_eq_add_neg]

omit [Fintype Ω] [Fintype Ψ] in
theorem sign_abs (z : Ω ⊕ Ψ) : |sign z| ≤ 1 := by cases z <;> simp [sign]

def pairShift (S : Vec → Ω → Ω) (T : Vec → Ψ → Ψ) (u : Vec) :=
  Sum.map (S u) (T u)

omit [Fintype Ω] [Fintype Ψ] in
theorem sign_fixed (S : Vec → Ω → Ω) (T : Vec → Ψ → Ψ) :
    Invariant (pairShift S T) sign := by
  intro u x
  cases x <;> rfl

theorem pair_fixed {S : Vec → Ω → Ω} {T : Vec → Ψ → Ψ}
    (s : Stationary P S) (t : Stationary Q T) :
    Stationary (half P Q) (pairShift S T) := by
  refine ⟨fun u f => ?_, fun z => ?_, fun u v z => ?_⟩
  · rw [half_E,half_E]
    exact congrArg (· / 2) (congrArg₂ (· + ·) (s.1 u (fun x => f (.inl x)))
      (t.1 u (fun x => f (.inr x))))
  · cases z <;> simp [pairShift,s.2.1,t.2.1]
  cases z <;> simp [pairShift,s.2.2,t.2.2]

end Gap.Pool

end PD3
