module

public import PD3.RelationLaw

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {π τ : Equiv.Perm X} {x : I → X} {σ : Equiv.Perm I} {i j : I} {r k l : ℕ}

variable {J : Type} [Fintype J] {d : I → ℕ} [Nonempty X]

omit [DecidableEq X] in
theorem rows (d : I → ℕ) (G : ∀ i, (Fin (d i) → X) → ℝ) :
    (batch (Σ i, Fin (d i)) X).E (fun y => ∏ i, G i (fun a => y ⟨i,a⟩)) =
      ∏ i, (batch (Fin (d i)) X).E (G i) := by
  simp only [Law.E]
  rw [Fintype.prod_sum (κ := fun i => Fin (d i) → X)
    (fun i x => (batch (Fin (d i)) X).mass x * G i x)]
  refine Fintype.sum_equiv (Equiv.piCurry (fun (i : I) (_ : Fin (d i)) => X)) _ _
    (fun y => ?_)
  rw [prod_mul_distrib]
  congr 1
  exact Fintype.prod_sigma (fun z : Σ i, Fin (d i) => (uniform X).mass (y z))

def Together (f : J → I) (R : J → J → Prop) := ∀ a b, f a = f b → R a b

abbrev Draw (d : I → ℕ) := Σ i, Fin (d i)

omit [Fintype I] [DecidableEq I] in
theorem grouped (R : Draw d → Draw d → Prop) :
    Together Sigma.fst R ↔ ∀ i a b, R ⟨i,a⟩ ⟨i,b⟩ := by
  refine ⟨fun h i a b => h _ _ rfl,?_⟩
  rintro h ⟨i,a⟩ ⟨j,b⟩ (rfl : i = j)
  exact h _ _ _

omit [Fintype I] [DecidableEq I] in
theorem nontrivial (u : ∀ i, 2 ≤ d i) :
    Supported (Together (Sigma.fst : Draw d → I)) := by
  intro R h
  rintro ⟨i,a⟩
  let b : Fin (d i) := ⟨0,by have := u i; omega⟩
  let c : Fin (d i) := ⟨1,by have := u i; omega⟩
  by_cases n : a = b
  · subst a
    exact ⟨⟨i,c⟩,by simp [b,c],h _ _ rfl⟩
  exact ⟨⟨i,b⟩,by simp [n],h _ _ rfl⟩

omit [DecidableEq X] in
theorem block_prob (π : Equiv.Perm X) (d : I → ℕ) :
    (batch (Draw d) X).prob (fun y => Together Sigma.fst (shape π y)) =
      ∏ i, (batch (Fin (d i)) X).prob (fun y => ∀ a b, Same π (y a) (y b)) := by
  have e (y : Draw d → X) :
      ind (Together Sigma.fst (shape π y)) =
        ∏ i, ind (∀ a b, Same π (y ⟨i,a⟩) (y ⟨i,b⟩)) := by
    simp [ind_forall,grouped,shape]
  simp only [Law.prob,e]
  exact rows d fun i y => ind (∀ a b, Same π (y a) (y b))

end Marks

end PD3
