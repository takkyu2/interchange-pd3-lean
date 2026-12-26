module

public import PD3.DeleteAverage
public import Toth34.Marks

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3

namespace Marks
variable {X : Type} [Fintype X] [DecidableEq X] {P Q : Finset X}
  {F : Finset X → ℝ} {A B : ℝ}

theorem orbit_concentration {Y : Type} [Fintype Y] (μ : Law Y) (f : Y → Finset X)
    (h : ∀ σ : Equiv.Perm X, μ.E (fun y => F ((f y).image σ)) = μ.E (fun y => F (f y)))
    (a : DeleteBound F A) (b : ∀ R, 0 ≤ F R ∧ F R ≤ A) (Q : Finset X) :
    (Q.card:ℝ)*|μ.E (fun y => F (f y)) - orbitMean F Q| ≤
      2*A*μ.E (fun y => |((f y).card:ℝ)-Q.card|) := by
  have e : μ.E (fun y => orbitMean F (f y)) = μ.E (fun y => F (f y)) := by
    unfold orbitMean
    rw [Law.swap]
    simp_rw [h]
    exact Law.const _ _
  rw [← e,← μ.const (orbitMean F Q),← μ.sub]
  refine (mul_le_mul_of_nonneg_left (abs_mean μ
    (g := fun y => |orbitMean F (f y)-orbitMean F Q|) fun _ => le_rfl)
    (Nat.cast_nonneg Q.card)).trans ?_
  rw [← Law.const_mul,← Law.const_mul]
  exact μ.mono fun y => orbit_est a b _ _

theorem bern_orbit (p : ℝ) (F : Finset X → ℝ) (σ : Equiv.Perm X) :
    (chooseSet X p).E (fun P => F (P.image σ)) = (chooseSet X p).E F := by
  have e : (chooseSet X p).image (image σ) = chooseSet X p :=
    marks_image _ _ _ σ.injective (fun _ => rfl)
      (fun y h => (h (σ.surjective y)).elim)
  rw [← Law.image_E, e]

variable [Nonempty X]
theorem batch_orbit (m : ℕ) (F : Finset X → ℝ) (σ : Equiv.Perm X) :
    (batch (Fin m) X).E (fun x => F ((pins x).image σ)) =
      (batch (Fin m) X).E (fun x => F (pins x)) := by
  unfold Law.E
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin m)) σ)
  intro x
  simp only [pins,image_image]
  rfl

theorem batch_deviation (m : ℕ) :
    (batch (Fin m) X).E (fun x => |((pins x).card:ℝ)-m|) ≤ (m:ℝ)*(m^2 / vol X) := by
  let μ := batch (Fin m) X
  have l : μ.prob (fun x => ¬Injective x) ≤ (m:ℝ)^2 / vol X := by
    have t := batch_touch (Fin m) (Equiv.refl X) 0
    simp only [shortage,Fintype.card_fin,Nat.cast_zero,zero_add,mul_one_div] at t
    refine (μ.prob_mono ?_).trans t
    intro x h
    unfold Injective at h
    push Not at h
    obtain ⟨i,j,a,b⟩ := h
    exact ⟨i,j,b,0,le_rfl,a⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg m))
  rw [Law.prob,← Law.const_mul]
  apply μ.mono
  intro x
  by_cases a : Injective x
  · simp [pins,card_image_of_injective _ a,a]
  have t : (pins x).card ≤ m := by
    simpa [pins] using (card_image_le (s := univ) (f := x))
  rw [ind_true a,mul_one,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr t))]
  exact sub_le_self _ (Nat.cast_nonneg _)



end Marks

end PD3
