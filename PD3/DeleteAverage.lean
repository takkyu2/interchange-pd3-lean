module

public import PD3.ArcDelete
public import PD3.MarkFlip
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3

namespace Marks
variable {X : Type} [Fintype X] [DecidableEq X] {P Q : Finset X}
  {F : Finset X → ℝ} {A B : ℝ}

def orbitMean (F : Finset X → ℝ) (P : Finset X) :=
  (uniform (Equiv.Perm X)).E fun σ => F (P.image σ)

theorem orbit_eq (F : Finset X → ℝ) (h : P.card = Q.card) :
    orbitMean F P = orbitMean F Q := by
  let e : {x // x ∈ P} ≃ {x // x ∈ Q} := Fintype.equivOfCardEq (by simpa using h)
  let π := e.extendSubtype
  have a : P.image π = Q := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun x hx => e.extendSubtype_mem x hx
    rw [card_image_of_injective _ π.injective, h]
  rw [orbitMean,orbitMean,← a,uniform_E,uniform_E]
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.mulRight π)
  intro σ
  rw [image_image]
  rfl

def DeleteBound (F : Finset X → ℝ) (A : ℝ) :=
  ∀ P, ∑ x ∈ P, |F (P.erase x) - F P| ≤ A

theorem orbit_prev (a : DeleteBound F A) (h : Q.card+1 = P.card) :
    (P.card:ℝ)*|orbitMean F Q-orbitMean F P| ≤ A := by
  let ν := uniform (Equiv.Perm X)
  let f (x : X) (σ : Equiv.Perm X) := |F ((P.image σ).erase (σ x)) - F (P.image σ)|
  have b (x) (hx : x ∈ P) : |orbitMean F Q-orbitMean F P| ≤ ν.E (f x) := by
    rw [orbit_eq F (Q := P.erase x) (by rw [card_erase_of_mem hx]; omega),
      orbitMean,orbitMean,← Law.sub]
    apply abs_mean
    intro σ
    rw [image_erase σ.injective]
  have t := sum_le_sum b
  rw [sum_const,nsmul_eq_mul,← Law.sum] at t
  refine t.trans (le_trans (ν.mono (g := fun _ => A) (fun σ => ?_)) (ν.const A).le)
  have z := a (P.image σ)
  rw [sum_image σ.injective.injOn] at z
  exact z

theorem orbit_steps (a : DeleteBound F A) (h : Q.card ≤ P.card) :
    (Q.card:ℝ)*|orbitMean F P-orbitMean F Q| ≤ A*((P.card:ℝ)-Q.card) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases h.eq_or_lt with e|e
    · rw [orbit_eq F e, e, sub_self,sub_self,abs_zero,mul_zero,mul_zero]
    obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt e)
    have b : (P.erase x).card+1 = P.card := by rw [card_erase_of_mem hx]; omega
    have l : ((P.erase x).card:ℝ)+1 = P.card := by exact_mod_cast b
    have u := orbit_prev a b
    rw [abs_sub_comm] at u
    have t := ih _ (erase_ssubset hx) (by omega)
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (orbitMean F (P.erase x)) _)
      (Nat.cast_nonneg Q.card)).trans ?_
    rw [mul_add]
    have v := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h)
      (abs_nonneg (orbitMean F P-orbitMean F (P.erase x)))
    exact (add_le_add (v.trans u) t).trans_eq (by rw [← l]; ring)

theorem orbit_est (a : DeleteBound F A) (b : ∀ R, 0 ≤ F R ∧ F R ≤ A) (P Q : Finset X) :
    (Q.card:ℝ)*|orbitMean F P-orbitMean F Q| ≤ 2*A*|(P.card:ℝ)-Q.card| := by
  have nn : 0 ≤ A := (b P).1.trans (b P).2
  rcases le_total Q.card P.card with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    exact (orbit_steps a h).trans (mul_le_mul_of_nonneg_right (by linarith)
      (sub_nonneg.mpr (Nat.cast_le.mpr h)))
  have r (R) : 0 ≤ orbitMean F R ∧ orbitMean F R ≤ A :=
    ⟨Law.nonneg_E _ (fun _ => (b _).1), (Law.mono _ (fun _ => (b _).2)).trans_eq
      (Law.const _ _)⟩
  have c : |orbitMean F P-orbitMean F Q| ≤ A := by
    rw [abs_le]
    constructor <;> linarith [(r P).1,(r P).2,(r Q).1,(r Q).2]
  have u := orbit_steps a h
  rw [abs_sub_comm] at u
  have t := mul_le_mul_of_nonneg_left c
    (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr h))
  rw [abs_sub_comm (P.card:ℝ),abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  linarith



end Marks

end PD3
