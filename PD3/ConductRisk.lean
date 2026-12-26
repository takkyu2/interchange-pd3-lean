module

public import PD3.ConductEdge
public import PD3.CloudDepth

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

open Current Probe
variable {p K ε : ℝ} {h w : I → Bool} {l m : List I} {S : Schedule I X} {a : I → ℝ}
  {U : Finset X} {τ : Equiv.Perm X} {u : X → X → ℝ}
open Alarm (split_events separated_subset sparse_part)
variable {F : (I → Bool) → Finset X} {q s d u₀ : ℝ}

def localTest (S : Schedule I X) (F : (I → Bool) → Finset X) :=
  ∀ x w v, (∀ i, (S.edge i).Touch x → w i = v i) → (x ∈ F w ↔ x ∈ F v)

omit [Fintype I] [DecidableEq I] [DecidableEq X] in
theorem fired_local : localTest S (fired S l) := by
  intro x w v g
  simp only [fired,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨i,m,t,f⟩ => ⟨i,m,t,(g i t).symm.trans f⟩,
    fun ⟨i,m,t,f⟩ => ⟨i,m,t,(g i t).trans f⟩⟩

omit [Fintype I] [DecidableEq I] in
theorem count_agree {A : Finset I} {w v : I → Bool} (h : ∀ i ∈ A, w i = v i) :
    Flags.count A w = Flags.count A v := by
  unfold Flags.count
  exact congrArg card (filter_congr (fun i m => by rw [h i m]))

omit [DecidableEq X] in
theorem failed_local : localTest S (failed G S l K) := by
  intro x w v g
  have c : Flags.count (Flags.incident S x) w = Flags.count (Flags.incident S x) v :=
    count_agree fun i m => g i (mem_filter.mp m).2
  have a (e : Bond X) (t : e.Touch x) :
      Flags.count (Flags.opportunities S l e) w = Flags.count (Flags.opportunities S l e) v :=
    count_agree fun i m => g i (by rw [(mem_filter.mp m).2]; exact t)
  simp only [failed,mem_filter,mem_univ,true_and,c]
  refine or_congr Iff.rfl ?_
  exact ⟨fun ⟨e,m,t,f⟩ => ⟨e,m,t,(a e t).symm.trans f⟩,
    fun ⟨e,m,t,f⟩ => ⟨e,m,t,(a e t).trans f⟩⟩

include C in
theorem product_local (e : ∀ i, S.edge i ∈ G.edges) (p₀ : I → Law Bool)
    (a : localTest S F) (b : 0 ≤ q)
    (d : ∀ x, (joint p₀).prob (fun w => x ∈ F w) ≤ q)
    {T : Finset X} (y : Packed G 2 T) :
    (joint p₀).prob (fun w => T ⊆ F w) ≤ q^T.card := by
  have u (x : X) (i : I) (t : (S.edge i).Touch x) : G.dist x (S.edge i).x ≤ 1 := by
    have p := G.step x _ (e i)
    rcases t with m|m
    · rw [← m,G.self]; omega
    rw [← m,G.self] at p; omega
  induction T using Finset.induction_on with
  | empty => simp [Law.prob]
  | @insert x T hx ih =>
    let A := Flags.incident S x
    have l (w v) : x ∈ F (blend A w v) ↔ x ∈ F w :=
      a _ _ _ fun i h => ite_eq_left (show i ∈ A from mem_filter.mpr ⟨mem_univ _,h⟩)
    have r (w v) : T ⊆ F (blend A w v) ↔ T ⊆ F v := by
      have k (z) (m : z ∈ T) : z ∈ F (blend A w v) ↔ z ∈ F v := by
        apply a
        intro i t
        apply ite_eq_right
        intro j
        have f := u x i (mem_filter.mp j).2
        have g := u z i t
        rw [C.symm] at g
        exact (not_le.mpr (y x (mem_insert_self ..) z (mem_insert_of_mem m)
          (by rintro rfl; contradiction))) (C.triangle f g)
      exact ⟨fun b z m => (k z m).mp (b m),fun b z m => (k z m).mpr (b m)⟩
    simp only [insert_subset_iff]
    rw [split_events p₀ A (fun w => x ∈ F w) (fun w => T ⊆ F w) l r,
      card_insert_of_notMem hx,pow_succ']
    exact mul_le_mul (d _) (ih fun u hu v hv => y u (mem_insert_of_mem hu) v
      (mem_insert_of_mem hv)) (Law.prob_mem _ _).1 b


include C in
theorem sparse_local (e : ∀ i, S.edge i ∈ G.edges) (p₀ : I → Law Bool)
    (a : localTest S F) (b : 0 ≤ q) (c : q ≤ 1) (g : 2 ≤ B)
    (d : ∀ x, (joint p₀).prob (fun w => x ∈ F w) ≤ q^12)
    {T : Finset X} (y : Sparse G B 2 T) :
    (joint p₀).prob (fun w => T ⊆ F w) ≤ q^T.card := by
  obtain ⟨U,h,w,v⟩ := separated_subset C T 2
  have k (x) : (T ∩ ball G x 2).card ≤ 12 := by
    refine le_trans ?_ (y x 1)
    refine card_le_card fun z m =>
      mem_inter.mpr ⟨(mem_inter.mp m).1,mem_ball.mpr ?_⟩
    rw [pow_one]
    exact (mem_ball.mp (mem_inter.mp m).2).trans g
  have s : T.card ≤ U.card * 12 :=
    (card_le_card v).trans (card_biUnion_le_card_mul _ _ _ (fun x _ => k x))
  refine ((joint p₀).prob_mono (fun _ l => h.trans l)).trans
    ((product_local C e p₀ a (pow_nonneg b _) d w).trans ?_)
  rw [← pow_mul,mul_comm]
  exact pow_le_pow_of_le_one b c s

theorem union_sparse {Y : Type} [Fintype Y] (μ : Law Y) (V W : Y → Finset X)
    (b : 0 ≤ q) (c : q ≤ 1)
    (d : ∀ T, Sparse G B 2 T → μ.prob (fun o => T ⊆ V o) ≤ (q^2)^T.card)
    (e : ∀ T, Sparse G B 2 T → μ.prob (fun o => T ⊆ W o) ≤ (q^2)^T.card)
    (T : Finset X) (s : Sparse G B 2 T) :
    μ.prob (fun o => T ⊆ V o ∪ W o) ≤ (2*q)^T.card := by
  let A := fun (U : Finset X) (o : Y) => T \ U ⊆ V o ∧ U ⊆ W o
  have m (U : Finset X) (h : U ∈ T.powerset) : μ.prob (A U) ≤ q^T.card := by
    have v := mem_powerset.mp h
    have t := card_sdiff_add_card_eq_card v
    rcases le_total U.card (T \ U).card with y|y
    · refine ((μ.prob_mono fun _ g => g.1).trans (d _ (sparse_part s sdiff_subset))).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_of_le_one b c (by omega)
    refine ((μ.prob_mono fun _ g => g.2).trans (e _ (sparse_part s v))).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one b c (by omega)
  apply le_trans _ ((sum_le_sum m).trans_eq ?_)
  · apply μ.prob_le_sum _ A
    intro o u
    refine ⟨T ∩ W o,mem_powerset.mpr inter_subset_left,?_,inter_subset_right⟩
    intro x hx
    obtain ⟨v,k⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (u v)).resolve_right (fun g => k (mem_inter.mpr ⟨v,g⟩))
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_pow]


end Conduct
end Gap

end PD3
