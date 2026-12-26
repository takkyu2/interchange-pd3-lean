module

public import PD3.CycleCount
public import PD3.Expansion

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

open Nat (factorial)
namespace Ewens

variable {I J : Type} [DecidableEq I] {d : I → ℕ} {A S : Finset I}

variable [Fintype I]

def proj (d : I → ℕ) : (Σ i, Fin (d i)) → I := Sigma.fst

theorem degree (d : I → ℕ) (S : Finset I) :
    (pile (proj d) S).card = order d S := by
  have e : pile (proj d) S = S.sigma (fun i => (univ : Finset (Fin (d i)))) := by
    ext z; simp [proj]
  rw [e,card_sigma]
  simp [order]

def number (d : I → ℕ) (S : Finset I) : ℝ := (choices (proj d) S).card

theorem number_rec (v : ∀ i, 0 < d i) (S : Finset I) :
    ((order d S:ℝ)+1) * number d S =
      ∑ A ∈ S.powerset, fac (order d A) * number d (S \ A) := by
  have e := count_eq (f := proj d) (fun i => ⟨⟨i,⟨0,v i⟩⟩,rfl⟩) S
  simp only [degree] at e
  unfold fac number
  exact_mod_cast e

theorem number_empty (d : I → ℕ) : number d ∅ = 1 := by
  have e : choices (proj d) ∅ = {(1 : Equiv.Perm (Σ i, Fin (d i)))} := by
    ext π
    rw [choices_mem,mem_singleton,Fits]
    constructor
    · intro t
      exact Equiv.ext fun x => t.1 x (by simp)
    rintro rfl
    exact ⟨fun _ _ => rfl,by simp⟩
  simp [number,e]

theorem moment_eq (v : ∀ i, 0 < d i) (S : Finset I) :
    scaledMoment d S = number d S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S = ∅
    · subst S
      rw [number_empty]
      simp [scaledMoment,moment,order]
    have u := Finset.nonempty_iff_ne_empty.mpr h
    have p : (0:ℝ) < order d S := Nat.cast_pos.mpr (sum_pos (fun i _ => v i) u)
    have m := moment_rec v S
    have n := number_rec v S
    have e : (∅ : Finset I) ∈ S.powerset := by simp
    rw [← add_sum_erase _ _ e] at m n
    have j : (∑ A ∈ S.powerset.erase ∅, fac (order d A) * scaledMoment d (S \ A)) =
         ∑ A ∈ S.powerset.erase ∅, fac (order d A) * number d (S \ A) := by
      apply sum_congr rfl
      intro A g
      obtain ⟨ne,b⟩ := mem_erase.mp g
      rw [ih _ (sdiff_ssubset (mem_powerset.mp b) (nonempty_iff_ne_empty.mpr ne))]
    rw [j] at m
    simp only [sdiff_empty,show order d ∅ = 0 by simp [order],fac_zero,one_mul] at m n
    apply mul_left_cancel₀ p.ne'
    linarith only [m,n]

omit [DecidableEq I] in
theorem order_univ (d : I → ℕ) :
    order d univ = Fintype.card (Σ i, Fin (d i)) := by simp [Fintype.card_sigma,order]

theorem product_integral (v : ∀ i, 0 < d i) :
    (∫ u, ∏ i, powerMass (d i) u ∂sticks) =
      (choices (proj d) univ).card / fac (Fintype.card (Σ i, Fin (d i))) := by
  rw [← order_univ,eq_div_iff (fac_pos _).ne',mul_comm]
  exact moment_eq v univ

end Ewens

end PD3
