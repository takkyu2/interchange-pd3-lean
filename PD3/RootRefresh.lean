module

public import PD3.EndpointDetection

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks Marks Gap Gap.Wind VectorOrder
variable {s η K : ℝ} {n r k m j : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {y : I → Point 3 n}

section
variable {X : Type} [Fintype X] [Nonempty X] {p : Fin k → Law X} {C : (I → X) → ℝ}

def toss (i : I) (q : (I → X) × X) := (update q.1 i q.2, q.1 i)

omit [Fintype I] [Fintype X] [Nonempty X] in
theorem toss_twice (i : I) : Involutive (toss (X := X) i) := by
  rintro ⟨y,z⟩
  simp [toss]

omit [Fintype I] [Fintype X] [Nonempty X] in
theorem selected_update (t : Injective a) (i : Fin k) (y : I → X) (z : X) :
    update y (a i) z ∘ a = update (y ∘ a) i z := by
  ext j; simp [update_apply,t.eq_iff]

theorem refresh_selected (t : Injective a) (i : Fin k)
    (h : ∀ (y : I → X) (z : X), C y * (p i).mass z =
      C (update y (a i) z) * (p i).mass (y (a i))) (f : (Fin k → X) → ℝ) :
    (batch I X).E (fun y => C y * refresh p i f (y ∘ a)) =
      (batch I X).E (fun y => C y * f (y ∘ a)) := by
  let A (v : (I → X) × X) := (batch I X).mass v.1 * (C v.1 *
    ((p i).mass v.2 * f (update (v.1 ∘ a) i v.2)))
  let B (v : (I → X) × X) := (batch I X).mass v.1 * (C v.1 *
    ((p i).mass v.2 * f (v.1 ∘ a)))
  have r : ∑ v, A v = ∑ v, B v := by
    apply Fintype.sum_equiv (toss_twice (X := X) (a i)).toPerm
    rintro ⟨y,z⟩
    change _ = B (toss (a i) (y,z))
    have e : (batch I X).mass (update y (a i) z) = (batch I X).mass y := rfl
    simp only [A,B,toss,selected_update t i,e]
    rw [← mul_assoc (C y),h y z,mul_assoc (C (update y (a i) z))]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at r
  simp only [A,B,← mul_sum,← sum_mul,Law.norm,one_mul] at r
  exact r

theorem selected_mean (t : Injective a)
    (h : ∀ (i : Fin k) (y : I → X) (z : X), C y * (p i).mass z =
      C (update y (a i) z) * (p i).mass (y (a i))) (f : (Fin k → X) → ℝ) :
    (batch I X).E (fun y => C y * f (y ∘ a)) = (batch I X).E C * (joint p).E f := by
  suffices ∀ (U : Finset (Fin k)) (g : (Fin k → X) → ℝ), (∀ i ∉ U, Ignores i g) →
      (batch I X).E (fun y => C y * g (y ∘ a)) = (batch I X).E C * (joint p).E g from
    this univ f (by simp)
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro g e
    have u : ∀ i, Ignores i g := by simpa using e
    rw [← Law.mul_const]
    exact Law.congr _ fun y => by
      have b : g = fun _ => g (y ∘ a) := funext fun z => ignores_all u z _
      rw [b,Law.const]
  | @insert i U iU ih =>
    intro g e
    rw [← refresh_selected t i (h i) g,ih, joint_refresh]
    intro j hj
    by_cases b : j = i
    · subst j; exact ignores_refresh p i g
    exact (e j (by simp [b,hj])).refresh_ne p b
end

end ArcRoot

end PD3
