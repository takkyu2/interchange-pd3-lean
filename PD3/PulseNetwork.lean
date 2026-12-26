module

public import PD3.Pulse

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Contact Gap
namespace Pulse

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (S : Schedule I X) (p : I → Law Bool) (l : List I) (w : I → Bool)
  {x y a b : X} {i : I} {G : Ground X} {d q : ℝ}
open Toth34.Grid

omit [DecidableEq I] [Fintype I] [DecidableEq X] in
theorem per_gate (i : I) (x : X) :
    ∑ y, ind (usable S l w x y i)*pay p w i ≤ ind ((S.edge i).Touch x)*pay p w i := by
  rw [← sum_mul,← one]
  exact mul_le_mul_of_nonneg_right (sum_le_sum fun _ _ => ind_mono And.left) ((p i).nonneg _)

omit [Fintype I] [DecidableEq X] in
theorem busy {x : X} (u : i ∈ l) (b : (S.edge i).Touch x) (a : w i = true) :
    ∑ y, flow S p l w x y ≤ 8 := by
  unfold flow
  rw [sum_comm,sum_eq_single_of_mem i (List.mem_toFinset.mpr u)]
  · refine (per_gate S p l w i x).trans ?_
    rw [ind_true b,one_mul]
    exact (single_le_sum (f := (p i).mass) (fun _ _ => (p i).nonneg _)
      (mem_univ _)).trans ((p i).norm.le.trans (by norm_num))
  intro j _ n
  apply sum_eq_zero
  intro y _
  have g : ¬usable S l w x y j :=
    fun h => Bool.noConfusion (a.symm.trans (h.2 i u (Ne.symm n) (Or.inl b)))
  rw [ind_false g,zero_mul]

variable {U : List (List I)} {P : Finset X}

omit [DecidableEq X] [Fintype I] in
theorem network (s : ∀ i ∈ U, G.Sweep S.edge i) (n : U.flatten.Nodup)
    (f : ∀ i, (p i).mass true = q) (m : 0 ≤ q) (t : U.length*q ≤ 1) :
    Network (flow S p U.flatten w) := by
  refine ⟨flow_positive S p U.flatten w,flow_symm S p U.flatten w,fun x => ?_⟩
  by_cases b : Alarm.fired S U.flatten w x
  · obtain ⟨i,hi,k,a⟩ := b
    exact busy S p U.flatten w hi k a
  unfold flow
  rw [sum_comm]
  refine le_trans (b := ∑ i ∈ U.flatten.toFinset, ind ((S.edge i).Touch x) * q) ?_ ?_
  · refine sum_le_sum fun i hi => (per_gate S p U.flatten w i x).trans ?_
    by_cases y : (S.edge i).Touch x
    · have a : w i = false := Bool.eq_false_iff.mpr fun e =>
        b ⟨_,List.mem_toFinset.mp hi,y,e⟩
      simp [pay,a,f]
    simp [y]
  rw [← sum_mul,Flags.total S U s n (fun e => ind (e.Touch x)),Flags.sum_mark]
  have u : ((G.edges.filter fun e => e.Touch x).card:ℝ) ≤ 8 := by exact_mod_cast G.degree x
  nlinarith only [t,mul_le_mul_of_nonneg_left u (mul_nonneg (Nat.cast_nonneg U.length) m)]

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem open_price (s : ∀ i ∈ U, G.Sweep S.edge i) (n : U.flatten.Nodup)
    (f : ∀ i, (p i).mass true = q) (t : d ≤ U.length*q)
    {e : Bond X} (h : e ∈ G.edges)
    (x₀ : ¬Alarm.fired S U.flatten w e.x) (y₀ : ¬Alarm.fired S U.flatten w e.y) :
    d ≤ flow S p U.flatten w e.x e.y := by
  let T := Flags.opportunities S U.flatten e
  have a : T ⊆ U.flatten.toFinset := filter_subset ..
  have b (i) (hi : i ∈ T) :
      ind (usable S U.flatten w e.x e.y i) * pay p w i = q := by
    have m := List.mem_toFinset.mp (a hi)
    have k : S.edge i = e := (mem_filter.mp hi).2
    have u : usable S U.flatten w e.x e.y i := by
      refine ⟨by rw [k]; exact Or.inl ⟨rfl,rfl⟩,fun j hj _ t => Bool.eq_false_iff.mpr ?_⟩
      intro r
      exact t.elim (fun y => x₀ ⟨j,hj,y,r⟩) (fun y => y₀ ⟨j,hj,y,r⟩)
    have c : w i = false := Bool.eq_false_iff.mpr fun g =>
      x₀ ⟨i,m,Or.inl (congrArg Bond.x k.symm),g⟩
    simp [u,pay,c,f]
  unfold flow
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg a
    (fun _ _ _ => mul_nonneg (ind_mem _).1 ((p _).nonneg _)))
  rw [sum_congr rfl b,sum_const,nsmul_eq_mul,show T.card = U.length from Flags.per_edge S U s n h]
  exact t

theorem available (s : ∀ i ∈ U, G.Sweep S.edge i) (n : U.flatten.Nodup)
    (f : ∀ i, (p i).mass true = q) (t : d ≤ U.length*q) (R : ℕ) (P : Finset X) :
    ReadyEdges G (flow S p U.flatten w) (Fine.blocked G R q S (l ++ U.flatten) P w) d := by
  have b (x) (a : x ∉ Fine.blocked G R q S (l ++ U.flatten) P w) :
      ¬Alarm.fired S U.flatten w x := by
    rintro ⟨i,hi,y,g⟩
    exact a (mem_union_right _ (Alarm.hot_iff.mpr
      ⟨x,mem_ball.mpr ((G.self _).trans_le (Nat.zero_le _)),
        Or.inr ⟨i,List.mem_append_right _ hi,y,g⟩⟩))
  exact fun _ h a c => open_price S p w s n f t h (b _ a) (b _ c)

end Pulse

end PD3
