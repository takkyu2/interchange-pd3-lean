module

public import PD3.ManyMarks
public import PD3.PhysicalBias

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

def batch (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X] :=
  joint fun _ : I => uniform X

def sample (I : Type) [Fintype I] [DecidableEq I] (μ : Law (Equiv.Perm X)) :=
  μ.pair (batch I X)

def Active (π : Equiv.Perm X) (x : I → X) (r : ℕ) := ∀ i, Long π (x i) r

omit [DecidableEq X] in
theorem draw_two (h : i ≠ j) (f : X → X → ℝ) :
    (batch I X).E (fun x => f (x i) (x j)) = Two.avg f := by
  rw [batch,← joint_refresh _ j]
  unfold refresh
  simp only [update_of_ne h,update_self]
  exact joint_eval _ i (fun z => (uniform X).E (f z))

omit [DecidableEq X] in
theorem batch_product (f : I → X → Prop) :
    (batch I X).prob (fun x => ∀ i, f i (x i)) =
      ∏ i, (uniform X).prob (f i) := by
  simpa only [batch,Law.prob,ind_forall,mem_univ,forall_const] using
    joint_prod (fun _ => uniform X) (fun i v => ind (f i v))

omit [DecidableEq X] in
theorem batch_active (I : Type) [Fintype I] [DecidableEq I] (π : Equiv.Perm X) (r : ℕ) :
    (batch I X).prob (fun x => Active π x r) = Pulse.population π r ^ Fintype.card I := by
  unfold Active
  rw [batch_product (fun _ : I => fun v => Long π v r),prod_const,card_univ]
  rfl

def shortage (I : Type) [Fintype I] (X : Type) [Fintype X] (r : ℕ) :=
  (Fintype.card I:ℝ)^2 * (((r:ℝ)+1)/vol X)

omit [DecidableEq X] in
theorem batch_touch (I : Type) [Fintype I] [DecidableEq I] (π : Equiv.Perm X) (r : ℕ) :
    (batch I X).prob (fun x => ∃ i j, i ≠ j ∧ Near π r (x i) (x j)) ≤ shortage I X r := by
  let B (z : I × I) (x : I → X) := z.1 ≠ z.2 ∧ Near π r (x z.1) (x z.2)
  have e (x : I → X) (h : ∃ i j, i ≠ j ∧ Near π r (x i) (x j)) :
      ∃ z ∈ univ, B z x := by
    obtain ⟨i,j,u⟩ := h
    exact ⟨(i,j),mem_univ _,u⟩
  have u (z : I × I) : (batch I X).prob (B z) ≤ ((r:ℝ)+1)/vol X := by
    by_cases n : z.1 = z.2
    · simp only [B,n,ne_eq,not_true_eq_false,false_and,Law.prob,ind_false not_false,
        Law.const]
      unfold vol
      positivity
    simp only [B,n,ne_eq,not_false_eq_true,true_and,Law.prob]
    rw [draw_two n (fun a b => ind (Near π r a b))]
    exact rare π id injective_id r
  refine ((batch I X).prob_le_sum univ B e).trans
    ((sum_le_sum fun z _ => u z).trans_eq ?_)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,shortage,pow_two]

theorem batch_miss (I : Type) [Fintype I] [DecidableEq I] (π : Equiv.Perm X) (r : ℕ) :
    (batch I X).prob (fun x => Active π x r ∧ ¬Spaced π x r) ≤ shortage I X r := by
  refine le_trans ((batch I X).prob_mono ?_) (batch_touch I π r)
  intro x h
  by_contra t
  exact h.2 (spaced_of h.1 fun i j n u => t ⟨i,j,n,u⟩)

variable (μ : Law (Equiv.Perm X))

def occupied (I : Type) [Fintype I] [DecidableEq I] (μ : Law (Equiv.Perm X)) (r : ℕ) :=
  (sample I μ).prob fun z => Spaced z.1 z.2 r

theorem active_mass (I : Type) [Fintype I] [DecidableEq I] (r : ℕ) :
    (sample I μ).prob (fun z => Active z.1 z.2 r) =
      μ.E (fun π => Pulse.population π r ^ Fintype.card I) := by
  rw [Law.prob,sample,Law.pair_E]
  exact μ.congr fun π => batch_active I π r

theorem loss (I : Type) [Fintype I] [DecidableEq I] (r : ℕ) :
    (sample I μ).prob (fun z => Active z.1 z.2 r ∧ ¬Spaced z.1 z.2 r) ≤ shortage I X r := by
  rw [Law.prob,sample,Law.pair_E]
  exact (μ.mono fun π => batch_miss I π r).trans_eq (μ.const _)

theorem occupied_bounds (I : Type) [Fintype I] [DecidableEq I] (r : ℕ) :
    μ.E (fun π => Pulse.population π r ^ Fintype.card I) - shortage I X r ≤ occupied I μ r ∧
    occupied I μ r ≤ μ.E (fun π => Pulse.population π r ^ Fintype.card I) := by
  rw [← active_mass μ I]
  refine ⟨sub_le_iff_le_add.mpr ?_,(sample I μ).prob_mono (fun _ h => h.long)⟩
  refine le_trans ?_ (add_le_add le_rfl (loss μ I r))
  rw [occupied,Law.prob,Law.prob,Law.prob,← Law.add]
  exact (sample I μ).mono fun z => (ind_mono (fun u => or_iff_not_imp_left.mpr
    (fun e => ⟨u,e⟩))).trans (ind_or ..)

end Marks

end PD3
