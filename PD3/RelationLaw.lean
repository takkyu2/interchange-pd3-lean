module

public import PD3.UniformOrder

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {π τ : Equiv.Perm X} {x : I → X} {σ : Equiv.Perm I} {i j : I} {r k l : ℕ}

variable [Nonempty X]

def shape (π : Equiv.Perm X) (x : I → X) (i j : I) := Same π (x i) (x j)

def accepts (Q : (I → I → Prop) → Prop) (σ : Equiv.Perm I) := Q (Same σ)

def orders (Q : (I → I → Prop) → Prop) := univ.filter (accepts Q)

def observed (μ : Law (Equiv.Perm X)) (Q : (I → I → Prop) → Prop) :=
  (sample I μ).prob (fun z => Q (shape z.1 z.2))

theorem select_orders (μ : Law (Equiv.Perm X)) (Q : (I → I → Prop) → Prop) (r : ℕ) :
    ∑ σ ∈ orders Q, score μ r σ =
      (sample I μ).prob (fun z => Spaced z.1 z.2 r ∧ Q (shape z.1 z.2)) := by
  simp only [score,Law.prob]
  rw [← Law.sum (sample I μ) (orders Q) (fun σ z => ind (exactOrder σ z.1 z.2 r))]
  apply Law.congr
  rintro ⟨π,x⟩
  have e (σ : Equiv.Perm I) (w : Next π x σ) (u : Injective x) :
        accepts Q σ ↔ Q (shape π x) := by
      have t : shape π x = Same σ := funext fun i => funext fun j => propext (w.reach u i j)
      rw [t]; rfl
  have f := select π x r (accepts Q) _ e
  rw [orders,sum_filter]
  change _ = ind (Spaced π x r ∧ Q (shape π x))
  rw [← f]
  apply sum_congr rfl
  intro σ _
  by_cases v : accepts Q σ <;> simp [v]

/-- No one-point blocks are required to distinguish ranked frequencies.
Tuples are still sampled independently, with replacement. -/
def Supported (Q : (I → I → Prop) → Prop) : Prop :=
  ∀ R, Q R → ∀ i, ∃ j, i ≠ j ∧ R i j

theorem observed_bounds (μ : Law (Equiv.Perm X)) {Q : (I → I → Prop) → Prop}
    (h : Supported Q) (r : ℕ) :
    ∑ σ ∈ orders Q, score μ r σ ≤ observed μ Q ∧
    observed μ Q ≤ (∑ σ ∈ orders Q, score μ r σ) + shortage I X r := by
  rw [select_orders]
  refine ⟨(sample I μ).prob_mono (fun _ t => t.2),?_⟩
  let P (z : Equiv.Perm X × (I → X)) := ∃ i j, i ≠ j ∧ Near z.1 r (z.2 i) (z.2 j)
  have a : (sample I μ).prob P ≤ shortage I X r := by
    rw [Law.prob,sample,Law.pair_E]
    exact (μ.mono fun π => batch_touch I π r).trans_eq (μ.const _)
  refine le_trans ?_ (add_le_add le_rfl a)
  unfold observed Law.prob
  rw [← Law.add]
  apply Law.mono
  rintro ⟨π,x⟩
  refine le_trans (ind_mono ?_) (ind_or ..)
  intro b
  apply or_iff_not_imp_right.mpr
  intro c
  have v (i j : I) (e : i ≠ j) : ¬Near π r (x i) (x j) :=
    fun t => c ⟨i,j,e,t⟩
  refine ⟨spaced_of ?_ v,b⟩
  intro i
  obtain ⟨j,d,u⟩ := h _ b i
  exact (far_long u (v i j d) π.injective).1

theorem relation_limit :
    ∀ᶠ s : ℝ in atTop, ∀ (I : Type) [Fintype I] [DecidableEq I]
      (Q : (I → I → Prop) → Prop), Supported Q →
      Tendsto (fun n => observed (spatialLaw s n) Q) atTop
        (𝓝 (theta 3 s ^ Fintype.card I *
          ((orders Q).card / (Nat.factorial (Fintype.card I):ℝ)))) := by
  filter_upwards [order_limit] with s h
  obtain ⟨R,v,u⟩ := h
  intro I _ _ Q t
  have a := tendsto_finsetSum (orders Q) (fun σ _ => u I σ)
  rw [sum_const,nsmul_eq_mul,vol,Fintype.card_perm,
    show ((orders Q).card:ℝ) * (theta 3 s ^ Fintype.card I /
      (Nat.factorial (Fintype.card I):ℝ)) =
      theta 3 s ^ Fintype.card I * ((orders Q).card /
        (Nat.factorial (Fintype.card I):ℝ)) by ring] at a
  have e := a.add (shortage_zero I v)
  rw [add_zero] at e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le a e
    (fun n => (observed_bounds _ t (R n)).1) (fun n => (observed_bounds _ t (R n)).2)

end Marks

end PD3
