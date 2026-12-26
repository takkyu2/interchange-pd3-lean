module

public import PD3.EntropyBudget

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

/-- Requiring both separating sets to be visited is implemented by
inclusion and exclusion on the four finite Dirichlet problems. -/
def both (c : Wiring S G) (p : G → Law Bool) (P A U V : Finset S)
    (r : ℝ) (x y : S) :=
  dropAt c p P A U r x y - dropAt c p (P ∪ V) A U r x y

def ExactOff (c : Wiring S G) (p : G → Law Bool) (Z : Finset S) (g : S → S → ℝ) :=
  ∃ f : S → ℝ, ∀ w, 0 < (joint p).mass w →
    ∀ x ∉ Z, c.perm w x ∉ Z → row c g w x = f x - f (c.perm w x)

omit [DecidableEq S] [Fintype S] in
theorem ExactOff.mono {g : S → S → ℝ} (d : ExactOff c p U g) (b : U ⊆ V) :
    ExactOff c p V g := by
  obtain ⟨f,h⟩ := d
  exact ⟨f,fun w p x e q => h w p x (mt (@b x) e) (mt (@b _) q)⟩

omit [Fintype S] in
theorem both_comm (c : Wiring S G) (p : G → Law Bool)
    (P A U V : Finset S) (r : ℝ) :
    both c p P A U V r = both c p P A V U r := by
  funext x y
  have d : P ∪ V ∪ U = P ∪ U ∪ V := by rw [union_assoc,union_comm V,← union_assoc]
  unfold both dropAt
  rw [d]
  ring

variable (h : Grounded c p P) (a : 0 ≤ r) {g : S → S → ℝ}
include h a

theorem exact_trace (A : Finset S) (d : ExactOff c p P g) :
    traceWith c p g (kernel c p P A r) = 0 := by
  obtain ⟨f,b⟩ := d
  rw [← shift g _ f (commuting h a A)]
  refine ((joint p).congr_on (g := fun _ => 0) ?_).trans ((joint p).const _)
  intro w s
  refine sum_eq_zero fun x _ => ?_
  by_cases l : x ∈ P
  · rw [opposite h a A _ l,mul_zero]
  by_cases m : c.perm w x ∈ P
  · rw [boundary h a A _ m,mul_zero]
  have e : row c (correct g f) w x = 0 := by
    change row c g w x + f (c.perm w x) - f x = 0
    rw [b w s x l m]
    ring
  rw [e,zero_mul]

theorem select_both (A : Finset S)
    (u : ExactOff c p (P ∪ U) g) (v : ExactOff c p (P ∪ V) g) :
    traceWith c p g (both c p P A U V r) = traceWith c p g (kernel c p P A r) := by
  have e : P ⊆ P ∪ V := subset_union_left
  have f : P ∪ V ⊆ P ∪ V ∪ U := subset_union_left
  have d : traceWith c p g (both c p P A U V r) =
      (traceWith c p g (kernel c p P A r) - traceWith c p g (kernel c p (P ∪ U) A r)) -
      (traceWith c p g (kernel c p (P ∪ V) A r) -
       traceWith c p g (kernel c p (P ∪ V ∪ U) A r)) := by
    simp only [traceWith,both,dropAt,mul_sub,sum_sub_distrib,Law.sub]
  rw [d,exact_trace (h.enlarge subset_union_left) a A u,exact_trace (h.enlarge e) a A v,
    exact_trace (h.enlarge (e.trans f)) a A (v.mono f)]
  ring

theorem shift_both (A U V : Finset S) (g : S → S → ℝ) (u : S → ℝ) :
    traceWith c p (correct g u) (both c p P A U V r) =
      traceWith c p g (both c p P A U V r) := by
  have b : Grounded c p (P ∪ U) := h.enlarge subset_union_left
  have d : Grounded c p (P ∪ V) := h.enlarge subset_union_left
  have l : Grounded c p (P ∪ V ∪ U) := d.enlarge subset_union_left
  apply shift
  intro x
  simp only [both,dropAt,Law.sub,commuting h a,commuting b a,commuting d a,commuting l a]

theorem centered_both (A U V : Finset S) (g : S → S → ℝ) :
    traceWith c p g (both c p P A U V r) ^ 2 ≤
      energy c p P g * freshEnergy c p
        (fun x y => both c p P A U V r y x - both c p P A U V r x x) := by
  let f := correct g (potential c p P g)
  let H := both c p P A U V r
  have e (x) : (joint p).E (fun w => row c f w x) * H x x = 0 := by
    by_cases t : x ∈ P
    · have b : Grounded c p (P ∪ U) := h.enlarge subset_union_left
      have d : Grounded c p (P ∪ V) := h.enlarge subset_union_left
      have l : Grounded c p (P ∪ V ∪ U) := d.enlarge subset_union_left
      have v₁ : x ∈ P ∪ V := mem_union_left _ t
      have v₂ : x ∈ P ∪ U := mem_union_left _ t
      simp only [H,both,dropAt,sub_zero,mul_zero,boundary h a A _ t,boundary b a A _ v₂,boundary d a A _ v₁,
        boundary l a A _ (mem_union_left U v₁)]
    rw [show (joint p).E (fun w => row c f w x) = 0 from centered h g x t,zero_mul]
  have b : (joint p).E (fun w => ∑ x,
      row c f w x * row c (fun x y => H y x - H x x) w x) = traceWith c p f H := by
    simp only [row,traceWith,mul_sub,Law.sum,Law.sub,Law.mul_const]
    exact sum_congr rfl fun x _ => sub_eq_self.mpr (e x)
  rw [← shift_both h a A U V g (potential c p P g),← b]
  exact expectation_cs c p f _


end Damped

end Current

end PD3
