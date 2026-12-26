module

public import PD3.PortStopped

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Alarm (separated_subset split_events sparse_part)
variable {S : Schedule I X} {F : (I → Bool) → Finset X} {q t K d s M : ℝ}
  {l m : List I} (P : I → Law Bool)

include C in
omit [DecidableEq I] [Fintype I] [DecidableEq X] in
theorem fringe_local (g : ∀ i, S.edge i ∈ G.edges) (f : localTest S F)
    {v w : I → Bool} (e : ∀ i, G.dist y (S.edge i).x ≤ 2*R+17 → w i = v i)
    (h : y ∈ fringe G R (F w)) : y ∈ fringe G R (F v) := by
  obtain ⟨x,b,u⟩ := (mem_filter.mp h).2
  refine mem_filter.mpr ⟨mem_univ _,x,b,(f _ w v ?_).mp u⟩
  intro i k
  have t : G.dist x (S.edge i).x ≤ 1 := by
    have d := G.step x _ (g i)
    rcases k with t|t
    · rw [← t,G.self]; omega
    rw [← t,G.self] at d; omega
  exact e _ ((C.triangle (mem_ball.mp b) t).trans (by omega))

include C in
theorem fringe_product (g : ∀ i, S.edge i ∈ G.edges) (f : localTest S F) {m : ℝ}
    (a : 0 ≤ m) (d : ∀ x, (joint P).prob (fun w => x ∈ fringe G R (F w)) ≤ m)
    {T : Finset X} (h : Packed G (4*R+34) T) :
    (joint P).prob (fun w => T ⊆ fringe G R (F w)) ≤ m^T.card := by
  induction T using Finset.induction_on with
  | empty => simp [Law.prob]
  | @insert x T hx ih =>
    let A := univ.filter fun i => G.dist x (S.edge i).x ≤ 2*R+17
    have e (w v) : x ∈ fringe G R (F (blend A w v)) ↔ x ∈ fringe G R (F w) := by
      have b (i) (u : G.dist x (S.edge i).x ≤ 2*R+17) : blend A w v i = w i :=
        ite_eq_left (show i ∈ A from mem_filter.mpr ⟨mem_univ i,u⟩)
      exact ⟨fringe_local C g f b, fringe_local C g f (fun i u => (b i u).symm)⟩
    have f (w v) : T ⊆ fringe G R (F (blend A w v)) ↔ T ⊆ fringe G R (F v) := by
      have b (y) (hy : y ∈ T) (i) (u : G.dist y (S.edge i).x ≤ 2*R+17) :
          blend A w v i = v i := by
        apply ite_eq_right
        intro j
        rw [C.symm] at u
        have t := C.triangle (mem_filter.mp j).2 u
        have r := h x (mem_insert_self ..) y (mem_insert_of_mem hy) (by rintro rfl; contradiction)
        omega
      exact ⟨fun t y hy => fringe_local C g f (b _ hy) (t hy),
        fun t y hy => fringe_local C g f (fun i u => (b _ hy i u).symm) (t hy)⟩
    simp only [insert_subset_iff]
    rw [split_events P A (fun w => x ∈ fringe G R (F w))
      (fun w => T ⊆ fringe G R (F w)) e f,card_insert_of_notMem hx,pow_succ']
    exact mul_le_mul (d _) (ih fun u hu v hv => h u (mem_insert_of_mem hu) v
      (mem_insert_of_mem hv)) (Law.prob_mem _ _).1 a


include C in
theorem fringe_sparse (b : 100000 ≤ B)
    (g : ∀ i, S.edge i ∈ G.edges) (f : localTest S F) {u : ℝ} (a : 0 ≤ u) (c : u ≤ 1)
    (d : ∀ x, (joint P).prob (fun w => x ∈ fringe G (B^j) (F w)) ≤ u^(6*2^(j+1)))
    {T : Finset X} (t : Sparse G B 2 T) :
    (joint P).prob (fun w => T ⊆ fringe G (B^j) (F w)) ≤ u^T.card := by
  obtain ⟨U,h,e,v⟩ := separated_subset C T (4*B^j+34)
  have k (x) : (T ∩ ball G x (4*B^j+34)).card ≤ 6*2^(j+1) := by
    have z := scale_growth b j
    have w : 0 < B^j := pow_pos (by omega) _
    apply le_trans _ (t x (j+1))
    refine card_le_card (fun y hy =>
      mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_ball.mpr ?_⟩)
    exact (mem_ball.mp (mem_inter.mp hy).2).trans (by omega)
  have s : T.card ≤ U.card * (6*2^(j+1)) :=
    (card_le_card v).trans (card_biUnion_le_card_mul _ _ _ (fun x _ => k x))
  refine ((joint P).prob_mono (fun _ l => h.trans l)).trans
    ((fringe_product C P g f (pow_nonneg a _) d e).trans ?_)
  rw [← pow_mul,mul_comm]
  exact pow_le_pow_of_le_one a c s


include C in
omit [DecidableEq X] in
theorem fringe_price (a : 0 ≤ q) (f : ∀ x, (joint P).prob (fun w => x ∈ F w) ≤ q)
    (R : ℕ) (x : X) :
    (joint P).prob (fun w => x ∈ fringe G R (F w)) ≤ size (R+16)*q := by
  refine ((joint P).prob_le_sum (ball G x (R+16)) (fun y w => y ∈ F w)
    (fun w (h : x ∈ fringe G R (F w)) => (mem_filter.mp h).2)).trans ((sum_le_sum fun y _ => f y).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by unfold size; exact_mod_cast C.ball_card x (R+16)) a


end Conduct
end Gap

end PD3
