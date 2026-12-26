module

public import PD3.OutputEntropy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}
namespace Damped
variable {A U V Z : Finset S} {r : ℝ} {x y : S}

/-- A set of stopped states that cannot send mass back to the interior. -/
def sealed (c : Wiring S G) (p : G → Law Bool) (U : Finset S) :=
  ∀ w, 0 < (joint p).mass w → ∀ x ∈ U, c.perm w x ∈ U

def spread (c : Wiring S G) (p : G → Law Bool) (P A Z : Finset S)
    (r : ℝ) (x y : S) :=
  if x ∈ P then 0 else variation c p P A Z r x y

variable (h : Grounded c p P) (a : 0 ≤ r)
include h a

theorem spread_row (A Z : Finset S) (e : U ⊆ P) (g : sealed c p U) (x : S) :
    (joint p).E (fun w => spread c p P A Z r x (c.perm w x) ^ 2) ≤
      4 * (outputEntropy c p P A Z r x - transition c p (outputEntropy c p P A Z r) x +
        (if x ∈ A then r*entropyBound Z else 0) +
        (if x ∈ P \ U then entropyBound Z else 0)) := by
  let H := outputEntropy c p P A Z r
  have c₀ : 0 ≤ entropyBound Z := zero_le_one.trans (entropy_ge Z)
  have d : 0 ≤ (if x ∈ A then r*entropyBound Z else 0) := by split <;> positivity
  by_cases hx : x ∈ P
  · have s := output_zero h a A Z hx
    have t : transition c p H x ≤ (if x ∈ P \ U then entropyBound Z else 0) := by
      by_cases k : x ∈ U
      · rw [ite_eq_right (show x ∉ P \ U from fun s => (Finset.mem_sdiff.mp s).2 k)]
        exact ((joint p).congr_on (g := fun _ => 0)
          (fun w b => output_zero h a A Z (e (g w b _ k)))).trans_le ((joint p).const _).le
      rw [ite_eq_left (mem_sdiff.mpr ⟨hx,k⟩)]
      exact ((joint p).mono (g := fun _ => entropyBound Z) (fun _ => output_bound h a A Z _)).trans_eq
        ((joint p).const _)
    simp only [spread,hx,↓reduceIte,zero_pow (by decide : 2 ≠ 0),Law.const,s]
    unfold H at t
    linarith only [d,t]
  have t : x ∉ P \ U := fun k => hx (mem_sdiff.mp k).1
  simp only [spread,hx,t,↓reduceIte,add_zero]
  apply (variation_row h a A Z hx).trans
  have k := mul_le_mul_of_nonneg_left (output_bound h a A Z x) a
  split <;> linarith only [k]

theorem spread_energy (A Z : Finset S) (e : U ⊆ P) (g : sealed c p U) :
    freshEnergy c p (spread c p P A Z r) ≤
      4 * ((r * A.card + (P \ U).card) * entropyBound Z) := by
  refine (sum_le_sum fun x _ => spread_row h a A Z e g x).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_sub_distrib,doubly,sub_self,zero_add]
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  ring

end Damped

end Current

end PD3
