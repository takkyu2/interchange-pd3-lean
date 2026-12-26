module

public import PD3.MarkFlip

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3


namespace Stein
open Equiv
variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}
  {c : I → I → ℝ} {R t v : ℝ}

abbrev draw (I : Type) [Fintype I] [DecidableEq I] := uniform (Perm I)

theorem left (g : Perm I) (F : Perm I → ℝ) :
    (draw I).E (fun σ => F (g * σ)) = (draw I).E F := by
  rw [draw,uniform_E,uniform_E]
  exact congrArg (· / vol (Perm I)) (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl)

theorem right (g : Perm I) (F : Perm I → ℝ) :
    (draw I).E (fun σ => F (σ * g)) = (draw I).E F := by
  rw [draw,uniform_E,uniform_E]
  exact congrArg (· / vol (Perm I)) (Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl)

omit [Fintype I] in
def fixOne (i : I) (τ σ : Perm I) := σ * swap i (σ.symm (τ i))

omit [Fintype I] in
theorem fixed (i : I) (τ σ : Perm I) : fixOne i τ σ i = τ i := by
  simp [fixOne]

omit [Fintype I] in
theorem fixed_other (i j : I) (τ σ : Perm I) (h : σ i = τ i) :
    fixOne j τ σ i = τ i := by
  by_cases e : i = j
  · rw [e,fixed]
  have z : i ≠ σ.symm (τ j) := fun d => e (τ.injective
    (h.symm.trans ((congrArg σ d).trans (σ.apply_symm_apply _))))
  rw [fixOne,Perm.mul_apply,swap_apply_of_ne_of_ne e z,h]

def fixPair (i j : I) (τ σ : Perm I) := fixOne j τ (fixOne i τ σ)

omit [Fintype I] in
theorem fixed_pair (i j : I) (τ σ : Perm I) :
    fixPair i j τ σ i = τ i ∧ fixPair i j τ σ j = τ j :=
  ⟨fixed_other _ _ _ _ (fixed ..),fixed ..⟩

omit [Fintype I] in
theorem shift_one (g : Perm I) (i : I) (τ σ : Perm I) :
    fixOne i (g*τ) (g*σ) = g * fixOne i τ σ := by
  have p : (g*σ).symm ((g*τ) i) = σ.symm (τ i) := by
    apply (g*σ).injective
    simp
  rw [fixOne,fixOne,p,mul_assoc]

theorem pin_mean (i j : I) (F : Perm I → ℝ) :
    (draw I).E (fun τ => (draw I).E (fun σ => F (fixPair i j τ σ))) = (draw I).E F := by
  let U := draw I
  have h (g : Perm I) : U.E (fun τ => U.E (fun σ => F (g * fixPair i j τ σ))) =
      U.E (fun τ => U.E (fun σ => F (fixPair i j τ σ))) := by
    simp only [fixPair,← shift_one]
    refine Eq.trans ?_ (left g (fun τ => U.E fun σ => F (fixPair i j τ σ)))
    exact U.congr fun τ => left g (fun σ => F (fixPair i j (g*τ) σ))
  have v := U.congr h
  rw [Law.const,Law.swap] at v
  refine v.symm.trans ?_
  rw [← U.const (U.E F)]
  exact U.congr fun τ => by rw [Law.swap]; simp only [U,right,Law.const]


theorem pin_indep {a b : Perm I → ℝ} (i j : I)
    (ha : ∀ τ, 0 ≤ a τ) (e : ∀ τ σ, a (fixPair i j τ σ) = a τ)
    (p : ∀ τ σ, |b (fixPair i j τ σ) - b σ| ≤ R) :
    |(draw I).E (fun σ => a σ * b σ) - (draw I).E a * (draw I).E b| ≤
      (draw I).E a * R := by
  let U := draw I
  rw [← pin_mean i j,← Law.mul_const,← Law.mul_const,← Law.sub]
  apply Marks.abs_mean
  intro τ
  simp only [e,Law.const_mul,← mul_sub,abs_mul,abs_of_nonneg (ha τ)]
  refine mul_le_mul_of_nonneg_left ?_ (ha τ)
  rw [← Law.sub]
  exact (Marks.abs_mean U (p τ)).trans_eq (Law.const ..)


end Stein

end PD3
