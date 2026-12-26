module

public import PD3.MotionPrice

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J j k r R : ℕ} (C : Chart 3 N G) {q : ℝ}


variable (S : Schedule I X) (p : I → Law Bool)

omit [DecidableEq I] [Fintype I] [Fintype X] in
theorem rapid_local {x : X} {v w : I → Bool}
    (u : near G R S.edge x w v) (e : rapid G R q S w x) : rapid G R q S v x :=
  fun z h => e z (fun i d => (h i d).trans (u i d).symm)

include C in
omit [DecidableEq I] [Fintype I] in
theorem hot_local (g : ∀ i, S.edge i ∈ G.edges) {l : List I} {y : X} {v w : I → Bool}
    (e : ∀ i, G.dist y (S.edge i).x ≤ 2*R+17 → w i = v i)
    (h : y ∈ hot G R q S l w) : y ∈ hot G R q S l v := by
  obtain ⟨x,b,r⟩ := hot_iff.mp h
  apply hot_iff.mpr
  have b' := mem_ball.mp b
  have u : near G R S.edge x w v :=
    fun i t => e _ ((C.triangle b' t).trans (by omega))
  refine ⟨x,b,?_⟩
  rcases r with r|⟨i,hi,k,m⟩
  · exact Or.inl (rapid_local S u r)
  have a : G.dist x (S.edge i).x ≤ R+1 := by
    have d := G.step x _ (g i)
    rcases k with t|t
    · rw [← t,G.self]; omega
    rw [← t,G.self] at d; omega
  exact Or.inr ⟨i,hi,k,(u i a).symm.trans m⟩

omit [DecidableEq X] [Fintype X] in
theorem split_events (U : Finset I) (E F : (I → Bool) → Prop)
    (h : ∀ w v, E (blend U w v) ↔ E w) (g : ∀ w v, F (blend U w v) ↔ F v) :
    (joint p).prob (fun w => E w ∧ F w) = (joint p).prob E * (joint p).prob F := by
  unfold Law.prob
  rw [← Current.blend_mean p U]
  simp only [h,g,ind_and,Law.const_mul,Law.mul_const]

include C in
theorem product_bound (g : ∀ i, S.edge i ∈ G.edges) {l : List I} {m : ℝ}
    (a : 0 ≤ m) (d : ∀ x, (joint p).prob (fun w => x ∈ hot G R q S l w) ≤ m)
    {T : Finset X} (h : Packed G (4*R+34) T) :
    (joint p).prob (fun w => T ⊆ hot G R q S l w) ≤ m^T.card := by
  induction T using Finset.induction_on with
  | empty => simp [Law.prob]
  | @insert x T hx ih =>
    let A := univ.filter fun i => G.dist x (S.edge i).x ≤ 2*R+17
    have e (w v) : x ∈ hot G R q S l (blend A w v) ↔ x ∈ hot G R q S l w := by
      have b (i) (u : G.dist x (S.edge i).x ≤ 2*R+17) : blend A w v i = w i :=
        ite_eq_left (show i ∈ A from mem_filter.mpr ⟨mem_univ i,u⟩)
      exact ⟨hot_local C S g b, hot_local C S g (fun i u => (b i u).symm)⟩
    have f (w v) : T ⊆ hot G R q S l (blend A w v) ↔ T ⊆ hot G R q S l v := by
      have b (y) (hy : y ∈ T) (i) (u : G.dist y (S.edge i).x ≤ 2*R+17) :
          blend A w v i = v i := by
        apply ite_eq_right
        intro j
        rw [C.symm] at u
        have t := C.triangle (mem_filter.mp j).2 u
        have r := h x (mem_insert_self ..) y (mem_insert_of_mem hy) (by rintro rfl; contradiction)
        omega
      exact ⟨fun t y hy => hot_local C S g (b _ hy) (t hy),
        fun t y hy => hot_local C S g (fun i u => (b _ hy i u).symm) (t hy)⟩
    simp only [insert_subset_iff]
    rw [split_events p A (fun w => x ∈ hot G R q S l w)
      (fun w => T ⊆ hot G R q S l w) e f,card_insert_of_notMem hx,pow_succ']
    exact mul_le_mul (d _) (ih fun u hu v hv => h u (mem_insert_of_mem hu) v
      (mem_insert_of_mem hv)) (Law.prob_mem _ _).1 a

include C in
theorem separated_subset (T : Finset X) (d : ℕ) :
    ∃ U ⊆ T, Packed G d U ∧ T ⊆ U.biUnion (fun x => T ∩ ball G x d) := by
  let F := T.powerset.filter (Packed G d)
  have n : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by
    intro x hx; simp at hx⟩⟩
  obtain ⟨U,e,b⟩ := exists_max_image F Finset.card n
  obtain ⟨sub,h⟩ := mem_filter.mp e
  refine ⟨U,mem_powerset.mp sub,h,?_⟩
  intro x hx
  by_contra v
  have t (y) (hy : y ∈ U) : d < G.dist y x := not_le.mp fun u =>
    v (mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨hx,mem_ball.mpr u⟩⟩)
  have p : x ∉ U := by
    intro f
    have l := t _ f
    rw [G.self] at l; omega
  have g : Packed G d (insert x U) := by
    intro y hy z hz e
    rcases mem_insert.mp hy with ey|u
    · subst y
      rw [C.symm]
      exact t _ ((mem_insert.mp hz).resolve_left (Ne.symm e))
    rcases mem_insert.mp hz with ez|v'
    · subst z
      exact t _ u
    exact h _ u _ v' e
  have c := b (insert x U) (mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset hx (mem_powerset.mp sub)),g⟩)
  rw [card_insert_of_notMem p] at c
  omega

end Alarm
end Gap

end PD3
