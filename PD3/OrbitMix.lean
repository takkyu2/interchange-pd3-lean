module

public import PD3.OrderEnergy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3


namespace Blocks
open Marks Equiv Equiv.Perm
variable {I : Type} [DecidableEq I] [Fintype I]
  {S B C : Finset I} {σ ρ : Perm I} {i j : I} {ε : ℝ}

def relabel (σ ρ : Perm I) := σ * ρ * σ⁻¹

omit [DecidableEq I] [Fintype I] in
theorem relabel_step (σ ρ : Perm I) (i : I) :
    relabel σ ρ (σ i) = σ (ρ i) := by simp [relabel]

theorem shuffle_congr {f g : Perm I → ℝ} (h : ∀ σ, σ.support ≤ S → f σ = g σ) :
    (shuffle S).E f = (shuffle S).E g := by
  rw [shuffle,Law.image_E,Law.image_E]
  exact Law.congr _ fun σ => h _ (fun i t => ((mem_support_ofSubtype i σ).mp t).choose)

theorem shuffle_abs {f : Perm I → ℝ} (h : ∀ σ, σ.support ≤ S → |f σ| ≤ ε) :
    |(shuffle S).E f| ≤ ε := by
  rw [shuffle,Law.image_E]
  exact (abs_mean _ (g := fun _ => ε) fun σ =>
    h _ (fun i t => ((mem_support_ofSubtype i σ).mp t).choose)).trans_eq (Law.const ..)

theorem relabel_mean (S : Finset I) (f : Perm I → ℝ) :
    (shuffle S).E (fun ρ => (shuffle S).E (fun σ => f (relabel σ ρ))) = (shuffle S).E f := by
  rw [Law.swap]
  refine (shuffle_congr (g := fun _ => (shuffle S).E f) ?_).trans (Law.const ..)
  intro σ h
  have a : (σ⁻¹).support ≤ S := by simpa using h
  exact (stable_mean S (fun ρ => f (ρ * σ⁻¹)) h).trans (symmetric_mean S f a)

theorem relabel_compare {f g : Perm I → ℝ} (h : ∀ ρ, ρ.support ≤ S →
    |(shuffle S).E (fun σ => f (relabel σ ρ)) - g ρ| ≤ ε) :
    |(shuffle S).E f - (shuffle S).E g| ≤ ε := by
  rw [← relabel_mean S f,← Law.sub]
  exact shuffle_abs h

theorem in_set (h : σ.support ≤ S) (i : I) : σ i ∈ S ↔ i ∈ S := by
  by_cases p : σ i = i
  · rw [p]
  exact iff_of_true (h (mem_support.mpr (σ.injective.ne p))) (h (mem_support.mpr p))

theorem in_image (h : σ.support ≤ S) : S.image σ = S := by
  ext i
  constructor
  · rintro u
    obtain ⟨j,t,rfl⟩ := mem_image.mp u
    exact (in_set h _).mpr t
  intro u
  exact mem_image.mpr ⟨σ.symm i,(in_set h _).mp (by rwa [apply_symm_apply]),apply_symm_apply ..⟩

end Blocks

end PD3
