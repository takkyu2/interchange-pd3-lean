module

public import PD3.GapTest
public import PD3.Changes

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)


/-- A deterministic pin destroys at most N potential roots from cycles
of length ≤ N. No independence between the roots is used. -/
theorem pin_loss {π : X → X} (e : Injective π) (A : Finset X) (N : ℕ) :
    (univ.filter fun x => (orbitIn univ π x).card ≤ N ∧
      ¬Disjoint (orbitIn univ π x) A).card ≤ A.card*N := by
  let f := fun x => (orbitIn univ π x).card
  let S := A.filter fun x => f x ≤ N
  have a : (univ.filter fun x => (orbitIn univ π x).card ≤ N ∧
      ¬Disjoint (orbitIn univ π x) A) ⊆ S.biUnion (orbitIn univ π) := by
    intro x hx
    obtain ⟨_,b,d⟩ := mem_filter.mp hx
    obtain ⟨y,hy,k⟩ := not_disjoint_iff.mp d
    have t := ((orbit_fiber (V := univ) e (fun _ _ => mem_univ _) x).symm ▸ hy :
      y ∈ univ.filter (fun z => orbitIn univ π z = orbitIn univ π x))
    have l := (mem_filter.mp t).2
    exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨k,by unfold f; rwa [l]⟩,
      by rw [l]; exact self_mem _ (mem_univ _)⟩
  exact (card_le_card a).trans ((card_biUnion_le_card_mul S _ N
    (fun x hx => (mem_filter.mp hx).2)).trans (Nat.mul_le_mul_right _ (card_filter_le ..)))

def avoid (C : Schedule I X) (A : Finset X) (B : X → Finset X) (w : I → Bool) :=
  univ.filter fun x => (B x).card < (orbitIn univ (C.spatial w) x).card ∧
    Disjoint (orbitIn univ (C.spatial w) x) A

variable [Nonempty X]

theorem count_avoid (A : Finset X) {B : X → Finset X} {t : ℕ} (h : ∀ x, (B x).card ≤ t)
    (N : ℕ) (w : I → Bool) :
    let f := (C.circuit.deck p).smallFraction
    (f N w - f t w) * vol X ≤ (avoid C A B w).card + (A.card:ℝ)*N := by
  let π := C.spatial w
  let T := fun b => univ.filter (fun x => (orbitIn univ π x).card ≤ b)
  let U := univ.filter (fun x => (orbitIn univ π x).card ≤ N ∧ ¬Disjoint (orbitIn univ π x) A)
  have d : T N ⊆ T t ∪ (avoid C A B w ∪ U) := by
    intro x hx
    by_cases a : (orbitIn univ π x).card ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩)
    apply mem_union_right
    by_cases k : Disjoint (orbitIn univ π x) A
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(h x).trans_lt (not_le.mp a),k⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2,k⟩)
  have s : (T N).card ≤ (T t).card + ((avoid C A B w).card + A.card*N) :=
    (card_le_card d).trans ((card_union_le ..).trans (Nat.add_le_add_left
      ((card_union_le ..).trans (Nat.add_le_add_left (pin_loss
        (show Injective π from sweep_inj C.circuit w C.order) A N) _)) _))
  simp only [Deck.smallFraction,companions_eq,← sub_div]
  rw [div_mul_cancel₀ _ (vol_pos X).ne',sub_le_iff_le_add']
  exact_mod_cast s

omit [Nonempty X] in
theorem mean_avoid (A : Finset X) {B : X → Finset X} (h : ∀ x, x ∈ B x) :
    (joint p).E (fun w => ((avoid C A B w).card:ℝ)) ≤
      ∑ x, (joint p).E (likelihood C p A (B x) x) := by
  simp only [← sum_ind,avoid,mem_filter,mem_univ,true_and]
  rw [Law.sum _ univ (fun x w => ind ((B x).card < (orbitIn univ (C.spatial w) x).card ∧
    Disjoint (orbitIn univ (C.spatial w) x) A))]
  exact sum_le_sum fun x _ => return_bound C p A (B x) x (h x)

theorem finite_gap {B : X → Finset X} (h : ∀ x, x ∈ B x)
    {t : ℕ} (ht : ∀ x, (B x).card ≤ t) (F : Finset X) {m : ℝ}
    (hm : 0 ≤ m) (hv : m ≤ vol X) {η : ℝ}
    (u : ∀ x, (chooseSet X (m/vol X)).E (fun A =>
      (joint p).E (likelihood C p (F ∪ A) (B x) x)) ≤ η) (N : ℕ) :
    let f := (C.circuit.deck p).smallFraction
    (joint p).E (f N) - (joint p).E (f t) ≤ η + (F.card + m)*N / vol X := by
  let L := chooseSet X (m/vol X)
  let f := (C.circuit.deck p).smallFraction
  have a (A : Finset X) :
      ((joint p).E (f N) - (joint p).E (f t)) * vol X ≤
      (∑ x, (joint p).E (likelihood C p (F ∪ A) (B x) x)) + ((F.card:ℝ) + A.card)*N := by
    rw [← Law.sub,← Law.mul_const]
    refine ((joint p).mono (count_avoid C p (F ∪ A) ht N)).trans ?_
    rw [Law.add,Law.const]
    exact add_le_add (mean_avoid C p _ h) (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_union_le F A) (Nat.cast_nonneg _))
  have g := L.mono a
  rw [Law.const,Law.add,Law.mul_const,Law.add,Law.const,mark_mean hm hv,
    Law.sum _ univ (fun x A => (joint p).E (likelihood C p (F ∪ A) (B x) x))] at g
  have d := g.trans (add_le_add_left (sum_le_sum (s := univ) fun x _ => u x) _)
  rw [sum_const,nsmul_eq_mul,card_univ,mul_comm (Fintype.card X:ℝ)] at d
  rw [← mul_div_cancel_right₀ η (vol_pos X).ne',← add_div,le_div_iff₀ (vol_pos X)]
  exact d

end Gap

end PD3
