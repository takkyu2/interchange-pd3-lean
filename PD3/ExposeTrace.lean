module

public import PD3.FirstTrace

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}

variable {A : Finset G} {g : S → S → ℝ}

/-- Conditioning only on the gates touching published cycles. The
unexposed circuit is still a product before the clear event is imposed. -/
theorem frozen_linear {J : (G → Bool) → ℝ}
    (e : within A J) (a : Conserved c g)
    (ok : ∀ w, J w ≠ 0 → Grounded (freeze c A w) p P) :
    (joint p).E (fun w => J w * singleFlow c P g w) =
    (joint p).E (fun w => J w * ind (Clear (c.perm w) P) *
      traceFlow (freeze c A w) p P g) := by
  rw [← blend_mean p A (fun w => J w * singleFlow c P g w),
    ← blend_mean p A (fun w => J w * ind (Clear (c.perm w) P) *
      traceFlow (freeze c A w) p P g)]
  refine (joint p).congr fun w => ?_
  simp only [e w,freeze_agree,Law.mul_const,Law.const_mul]
  by_cases b : J w = 0
  · simp [b]
  have r := linear_identity (ok w b) (g := g)
    (fun u v => a (blend A w u) (blend A w v))
  rw [mul_assoc]
  exact congrArg (J w * ·) r

def residualTrace (c : Wiring S G) (p : G → Law Bool) (P : Finset S)
    (g : S → S → ℝ) (U : Finset S) (w : G → Bool) :=
  traceFlow (freeze c (exposed c U) w) p (P ∪ U) g

def oneFlow (c : Wiring S G) (P : Finset S)
    (J : Finset S → (G → Bool) → ℝ) (g : S → S → ℝ) (w : G → Bool) :=
  let π := c.perm w
  let D := dead π P
  ∑ C ∈ internal π P, J (D \ C) w * ∑ z ∈ C, row c g w z

def refFlow (c : Wiring S G) (p : G → Law Bool) (P : Finset S)
    (J : Finset S → (G → Bool) → ℝ) (g : S → S → ℝ) (w : G → Bool) :=
  let D := dead (c.perm w) P
  J D w * residualTrace c p P g D w

variable {J : Finset S → (G → Bool) → ℝ}

omit [Fintype G] in
theorem oneFlow_sum (c : Wiring S G) (P : Finset S)
    (J : Finset S → (G → Bool) → ℝ) (g : S → S → ℝ) (w : G → Bool) :
    (∑ U, gateWeight c P J U w * singleFlow c (P ∪ U) g w) = oneFlow c P J g w := by
  refine Eq.trans ?_ (single_weight (c.perm w) P
    (fun U C => J U w * ∑ z ∈ C, row c g w z))
  refine sum_congr rfl fun U _ => ?_
  by_cases a : Published (c.perm w) P U <;> by_cases b : Single (c.perm w) (P ∪ U) <;>
    simp [gateWeight,takeWeight,singleFlow,a,b]

theorem refFlow_sum (c : Wiring S G) (p : G → Law Bool) (P : Finset S)
    (J : Finset S → (G → Bool) → ℝ) (g : S → S → ℝ) (w : G → Bool) :
    (∑ U, gateWeight c P J U w * ind (Clear (c.perm w) (P ∪ U)) *
      residualTrace c p P g U w) = refFlow c p P J g w := by
  refine Eq.trans ?_ (clear_weight (c.perm w) P (fun U => J U w * residualTrace c p P g U w))
  refine sum_congr rfl fun U _ => ?_
  by_cases a : Published (c.perm w) P U <;> by_cases b : Clear (c.perm w) (P ∪ U) <;>
    simp [a,b,gateWeight,takeWeight]

theorem exposure_linear (a : Conserved c g) (e : ∀ U, within (exposed c U) (J U))
    (ok : ∀ U w, Published (c.perm w) P U → J U w ≠ 0 →
      Grounded (freeze c (exposed c U) w) p (P ∪ U)) :
    (joint p).E (oneFlow c P J g) = (joint p).E (refFlow c p P J g) := by
  have s (U) : within (exposed c U) (gateWeight c P J U) :=
    held_weight c P U (J U) (e U)
  have r (U) (w) (h : gateWeight c P J U w ≠ 0) :
      Grounded (freeze c (exposed c U) w) p (P ∪ U) := by
    by_cases z : Published (c.perm w) P U
    · exact ok U w z (by simpa [gateWeight,takeWeight,z] using h)
    exact (h (ite_eq_right z)).elim
  rw [← funext (oneFlow_sum c P J g),← funext (refFlow_sum c p P J g)]
  rw [Law.sum,Law.sum]
  exact sum_congr rfl (fun U _ => frozen_linear (s U) a (r U))


end Current

end PD3
