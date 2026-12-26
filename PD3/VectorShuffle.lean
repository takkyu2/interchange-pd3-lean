module

public import PD3.VectorExchange
public import PD3.SnapMix

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace VectorOrder
open Gap Gap.Wind Marks Pulse Pin TraceArc MarkedCurrent PD3.Dyadic Real
set_option synthInstance.maxSize 512
variable {s H L ε : ℝ} {n r m : ℕ} {d : Fin 3} {ω : Ω} {σ : State n}
  {I : Type} [Fintype I] [DecidableEq I]

def VectorReorders (s : ℝ) (R : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ → ℕ) (l q : ℕ → ℝ), Polylog (fun n => (m n:ℝ)) → Polylog l → Polylog q →
      ∃ z : ℕ → ℝ, PowerDecay z ∧ ∀ᶠ n in atTop, 0 ≤ l n → 0 ≤ q n →
        ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = m n →
        ∀ f : Test I, Small f (l n) → Smooth f (q n) →
          |∫ ω, vectorGap s n (R n) f ω ∂law 3 s| ≤ z n


theorem vector_shuffle :
    ∀ᶠ s : ℝ in atTop, ∃ R k, admissible k R ∧ VectorReorders s R := by
  filter_upwards [setup_order,eventually_gt_atTop 0] with s h hs
  obtain ⟨R,E,k,p,a,b,c,d,t⟩ := h
  refine ⟨R,k,⟨p,t.mono (fun _ u => ⟨u.1,u.2.1⟩)⟩,?_⟩
  intro m l q v y w
  have e := Marks.bill_small a b c d v y (w.mul (slow_const 3))
  refine ⟨_,(((rare_leg hs).power.prod ((slow_const 12).mul y)).add e),?_⟩
  filter_upwards [t,readable] with n g u
  intro h₁ h₂ I _ _ i f j o
  have z := vector_delta hs g.2.2 h₁ h₂ j o
  rw [i] at z
  have d := vectorGap_compare hs h₁ j (R n) u
  have y (a b : ℝ) : |a| ≤ |a-b| + |b| := by simpa using abs_sub_le a b 0
  exact (y ..).trans (add_le_add d z)


def firstTest (f : Payoff I) : Test I :=
  fun S ρ a b => f S ρ a (fun i => b i 0)

omit [Fintype I] [DecidableEq I] in
theorem first_smooth {f : Payoff I} (a : Regular f H) :
    Smooth (firstTest f) (2*H) := by
  intro S ρ x y z w u p q
  unfold firstTest
  rw [show 2*H*u = H*(u+u) by ring]
  refine a _ _ _ _ _ _ _ _ p p (fun i => ?_) (fun i => ?_)
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (q i 0)
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (q i 0)

theorem VectorReorders.first {R : ℕ → ℕ} (h : VectorReorders s R) : Reorders s R := by
  intro m l q v a b
  obtain ⟨z,p,o⟩ := h m _ _ v a ((slow_const 2).mul b)
  refine ⟨z,p,?_⟩
  filter_upwards [o] with n t
  intro l h I _ _ i f e d
  exact t l (by positivity) I i (firstTest f) (fun _ _ _ _ => e ..) (first_smooth d)

end VectorOrder

end PD3
