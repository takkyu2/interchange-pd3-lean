module

public import PD3.CrossCost

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
open Current
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)
  {r x : X} {t l i a M : ℕ} {U A B : Finset X} {w v : I → Bool}

/-- Both terminal sites are observable. The gap between the two segments
does not occur in this hypothesis. -/
def TwoInitial (r x : X) (t l : ℕ) (H : (I → Bool) → ℝ) :=
  ∀ v w, (∀ j ≤ t, (C.spatial v)^[j] r = (C.spatial w)^[j] r) →
    (∀ j ≤ l, (C.spatial v)^[j] x = (C.spatial w)^[j] x) → H v = H w

def takeTwo (r x : X) (t l : ℕ) (U A B : Finset X) (w : I → Bool) :=
  let D := Crossing.mk C p A B r x w
  B = region C r t U w ∧ x ∉ A ∧ r ∉ A ∧ D.z ∉ D.P ∧
    Fintype.card I * l ≤ lag (C.circuit.perm w) D.P D.y + 1

def seenTwo (r x : X) (A B : Finset X) (v w : I → Bool) :=
  let D := Crossing.mk C p A B r x w
  observeTwo C.circuit.wiring D.P D.Q D.o D.y v =
    observeTwo C.circuit.wiring D.P D.Q D.o D.y w

theorem pair_prefix (g : takeTwo C p r x t l U A B w) :
    let D := Crossing.mk C p A B r x w
    Fintype.card I * t ≤ lag (C.circuit.perm w) D.Q D.o + 1 := by
  intro D
  have z := D.far_tip g.2.2.2.1
  have u : (C.circuit.perm w)^[lag (C.circuit.perm w) D.Q D.o+1] D.o =
      (C.circuit.first,D.z.2) := Prod.ext z.1 rfl
  obtain ⟨i,j,e⟩ := first_phase C w u
  rw [j]
  refine Nat.mul_le_mul_left _ (le_of_not_gt fun a => z.2 ?_)
  change D.z.2 ∈ B
  rw [g.1]
  exact mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr a,e⟩)

theorem seen_lag {Q : Finset (I × X)} (P : Finset X) (a : root C x ∈ Q)
    (e : observeArc C.circuit.wiring (face C.circuit.first P) Q (root C x) v =
      observeArc C.circuit.wiring (face C.circuit.first P) Q (root C x) w) :
    lag (C.circuit.perm v) Q (root C x) = lag (C.circuit.perm w) Q (root C x) := by
  have b := (((read_fiber C.circuit.wiring (face C.circuit.first P) a w) v).mp e).1
  exact (inputs_eq (pin_live (C.circuit.perm w) a) (τ := C.circuit.perm v) (fun z hz =>
    output_eq C.circuit.wiring z w v fun i hi =>
      (b i ((exposed_iff ..).mpr ⟨z,mem_union_right _ hz,hi⟩)).symm)).1

theorem pair_const (e : seenTwo C p r x A B v w) (g : takeTwo C p r x t l U A B w) :
    (∀ j ≤ t, (C.spatial v)^[j] r = (C.spatial w)^[j] r) ∧
    (∀ j ≤ l, (C.spatial v)^[j] x = (C.spatial w)^[j] x) ∧ takeTwo C p r x t l U A B v := by
  let D := Crossing.mk C p A B r x w
  let H := insert x (insert r A)
  have a : D.o ∈ D.Q := mem_union_left _ D.source
  have e₁ : observeArc C.circuit.wiring D.P D.Q D.o v =
      observeArc C.circuit.wiring D.P D.Q D.o w := congrArg Prod.fst e
  have e₂ : observeArc C.circuit.wiring D.P D.P D.y v =
      observeArc C.circuit.wiring D.P D.P D.y w := congrArg Prod.snd e
  have b (j : ℕ) (h : j ≤ t) : (C.spatial v)^[j] r = (C.spatial w)^[j] r := by
    have y := seen_initial C H a e₁ ((Nat.mul_le_mul_left _ h).trans (pair_prefix C p g))
    rw [root,C.repeat_period,C.repeat_period] at y
    exact (Prod.mk.inj y).2
  have c (j : ℕ) (h : j ≤ l) : (C.spatial v)^[j] x = (C.spatial w)^[j] x := by
    have y := seen_initial C H D.target e₂ ((Nat.mul_le_mul_left _ h).trans g.2.2.2.2)
    rw [root,C.repeat_period,C.repeat_period] at y
    exact (Prod.mk.inj y).2
  have d := seen_tip e₁ a
  refine ⟨b,c,g.1.trans (region_eq C U b).symm,g.2.1,g.2.2.1,?_,?_⟩
  · change Current.tip (C.circuit.wiring.perm v) D.Q D.o ∉ D.P
    rw [d]
    exact g.2.2.2.1
  exact g.2.2.2.2.trans_eq (congrArg Nat.succ (seen_lag C H D.target e₂).symm)

end Gap

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
open Current
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)
  {r x : X} {t l i a M : ℕ} {U A B : Finset X} {w v : I → Bool}
variable {H : (I → Bool) → ℝ}

theorem pay_cell (h : TwoInitial C r x t l H) (U A B : Finset X) :
    let P := pins C (insert r A) x
    let Q := stop C (insert r A) B x
    (joint p).E (fun w => H w * ind (takeTwo C p r x t l U A B w) *
      ind (Route.exit (C.circuit.perm w) P (root C r) = some (root C x))) =
      (joint p).E (fun w => H w * ind (takeTwo C p r x t l U A B w) *
        afterTwo C.circuit.wiring p P Q (root C r) (root C x) w) := by
  intro P Q
  apply two_payoff C.circuit.wiring p (show P ⊆ Q from subset_union_left)
    (show root C r ∈ P by simp [P,pins,root]) (start C _ x)
  intro v w e
  by_cases a : takeTwo C p r x t l U A B w
  · obtain ⟨f,g,b⟩ := pair_const C p e a
    rw [ind_true a,ind_true b,h v w f g]
  have k : ¬ takeTwo C p r x t l U A B v := fun g => a (pair_const C p e.symm g).2.2
  rw [ind_false a,ind_false k,mul_zero,mul_zero]

theorem pay_single (h : TwoInitial C r x t l H) (p₀ : ∀ w, 0 ≤ H w) (U A : Finset X) :
    let P := pins C (insert r A) x
    (joint p).E (fun w => H w * ind (takeTwo C p r x t l U A (region C r t U w) w) *
      ind (Route.exit (C.circuit.perm w) P (root C r) = some (root C x))) ≤
      (joint p).E (fun w => H w * (Crossing.mk C p A (region C r t U w) r x w).pay) := by
  intro P
  have sumone (w : I → Bool) (f : Finset X → ℝ) :
      ∑ B, H w * ind (takeTwo C p r x t l U A B w) * f B =
        H w * ind (takeTwo C p r x t l U A (region C r t U w) w) * f (region C r t U w) := by
    apply sum_eq_single_of_mem _ (mem_univ _)
    intro B _ b
    rw [ind_false (fun g => b g.1),mul_zero,zero_mul]
  have y := sum_congr (s₁ := (univ : Finset (Finset X))) rfl
    (fun B _ => pay_cell C p h U A B)
  rw [← Law.sum,← Law.sum] at y
  simp only [sumone] at y
  refine le_trans (le_of_eq y) ((joint p).mono_on ?_)
  intro w hw
  let D := Crossing.mk C p A (region C r t U w) r x w
  change H w * ind _ * D.h D.z ≤ H w * (ind _ * D.h D.z)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (ind_mono ?_) (D.h_unit hw D.z).1) (p₀ w)
  exact fun g => ⟨g.2.1,g.2.2.1,g.2.2.2.1⟩

end Gap

end PD3
