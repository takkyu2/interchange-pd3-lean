module

public import PD3.ReadShape
public import PD3.GapMass
public import PD3.Subtest

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)


def markedTest (T U : Finset X) (o : SampleSpace I X) :=
  let i := C.circuit.first
  ∀ z ∈ face i U, C.circuit.wiring.hits (face i T ∪ face i o.1) (face i T \ face i o.1) o.2 z

theorem one_exception {F B T : Finset X} {x : X} {o : SampleSpace I X}
    (nx : x ∉ F ∪ o.1) (e : T ⊆ obstacles C F B x o) :
    ∃ U ∈ powersetCard (T.card-1) T, markedTest C T U o := by
  let π := C.circuit.perm o.2
  let i := C.circuit.first
  let Q := face i T ∪ face i o.1
  let r := π.symm (tip C (F ∪ o.1) B x o.2)
  let u := fun y : X => r ∈ Current.inputs π Q (i,y)
  have a : (T.filter u).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    have y' := mem_filter.mp hy
    have z' := mem_filter.mp hz
    exact (Prod.mk.inj (Current.input_unique (mem_union_left _ ((in_face ..).mpr ⟨rfl,y'.1⟩))
      (mem_union_left _ ((in_face ..).mpr ⟨rfl,z'.1⟩)) y'.2 z'.2)).2
  have d := T.card_filter_add_card_filter_not u
  obtain ⟨U,b,c⟩ := exists_subset_card_eq (show T.card-1 ≤ (T.filter (fun y => ¬u y)).card
    by omega)
  refine ⟨U,mem_powersetCard.mpr ⟨b.trans (filter_subset ..),c⟩,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  have k := mem_filter.mp (b hy)
  have s : face i o.1 ⊆ pins C (F ∪ o.1) x :=
    image_subset_image (fun _ h => mem_insert_of_mem (mem_union_right _ h))
  have n : root C x ∉ face i o.1 := by
    simpa [root,i] using (not_or.mp (mt mem_union.mpr nx)).2
  have t : (i,y) ∈ explored C (F ∪ o.1) B x o.2 := (in_slice ..).mp (e k.1)
  refine Current.test_success (show pins C (F ∪ o.1) x ⊆ stop C (F ∪ o.1) B x
    from subset_union_left) s n t ((in_face ..).mpr ⟨rfl,k.1⟩) ?_
  intro v hv g
  have m : v = r := by
    unfold r tip
    exact (π.eq_symm_apply).mpr g
  rw [m] at hv
  exact k.2 hv

variable [Nonempty X]

omit [Nonempty X] in
theorem marked_price {m : ℝ} (T U : Finset X) :
    (rateLaw X p m).prob (markedTest C T U) =
      C.circuit.wiring.success p (face C.circuit.first T) (face C.circuit.first U)
        (pinLaw X C.circuit.first m) := by
  rw [Law.prob,rateLaw,Law.pair_E,Wiring.success,pin_E]
  rfl

theorem obstacle_price (a : Levels) (sp : Finset X → Prop)
    (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : (C.circuit.deck p).OnePoint a sp)
    {m : ℝ} (hn : a.N₀ ≤ m) (hv : m ≤ vol X)
    (T : Finset X) (ht : sp T) (hk : Levels.count T.card a.δ ≤ m)
    (F B : Finset X) (x : X) :
    (rateLaw X p m).prob (fun o => x ∉ F ∪ o.1 ∧ T ⊆ obstacles C F B x o) ≤
      (2*a.δ)^(T.card-1) := by
  by_cases b : 2 ≤ T.card
  case neg =>
    rw [show T.card - 1 = 0 by omega,pow_zero]
    exact (Law.prob_mem _ _).2
  have g : 0 < T.card - 1 := by omega
  refine ((rateLaw X p m).prob_le_sum (powersetCard (T.card-1) T)
    (fun U => markedTest C T U) (fun _ k => one_exception C k.1 k.2)).trans ?_
  have u (U) (hu : U ∈ powersetCard (T.card-1) T) :
      (rateLaw X p m).prob (markedTest C T U) ≤ a.δ^(T.card-1) := by
    obtain ⟨s,e⟩ := mem_powersetCard.mp hu
    rw [marked_price]
    apply ((C.circuit.deck p).sparse_subtest a sp size few one hn hv T ht hk U s).trans
    rw [e]
    apply pow_le_pow_left₀ (div_nonneg (mul_nonneg (half_pos a.pos).le (Nat.cast_nonneg _))
      (Nat.cast_nonneg _))
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (↑(T.card-1 : ℕ):ℝ))]
    have d : (T.card:ℝ) ≤ 2 * (↑(T.card-1 : ℕ):ℝ) := by
      exact_mod_cast (show T.card ≤ 2*(T.card-1) by omega)
    linarith only [mul_le_mul_of_nonneg_left d a.pos.le]
  apply (sum_le_sum u).trans
  rw [sum_const,nsmul_eq_mul,card_powersetCard,Nat.choose_symm (by omega),
    Nat.choose_one_right,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show T.card ≤ 2^(T.card-1) by
    have := Nat.lt_two_pow_self (n := T.card-1); omega)) (pow_nonneg a.pos.le _)

end Gap

end PD3
