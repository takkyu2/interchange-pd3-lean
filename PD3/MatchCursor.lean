module

public import PD3.MatchTravel
public import PD3.SliceArc

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Sync

open Toth34 Toth34.Readers Toth34.Route
variable {I X : Type} [DecidableEq X] [Fintype I] [DecidableEq I] (S : Schedule I X)
  {G : Ground X} {l L : List I} {x y : X} {w : I → Bool} {q : ℝ} {R : ℕ}

def cursor (P : List I) := S.circuit.next^[P.length] S.circuit.first

omit [DecidableEq X] in
theorem cursor_first : cursor S [] = S.circuit.first := rfl

omit [DecidableEq X] in
theorem cursor_end : cursor S S.order = S.circuit.first := by
  rw [cursor,S.length,S.circuit.back]

omit [DecidableEq X] in
theorem cursor_step (P : List I) (i : I) :
    cursor S (P ++ [i]) = S.circuit.next (cursor S P) := by
  rw [cursor,List.length_append,List.length_singleton,iterate_succ_apply'];rfl

omit [DecidableEq X] in
theorem cut_trace {P Q : List I} (h : P ++ Q = S.order) :
    trace S.circuit.next S.circuit.first P.length = P ∧
      trace S.circuit.next (cursor S P) Q.length = Q := by
  have t := S.first_tour
  have e : Fintype.card I = P.length + Q.length := by rw [← S.length,← h,List.length_append]
  rw [Circuit.tour,e,trace_add,← h] at t
  exact List.append_inj t (trace_length ..)

omit [DecidableEq X] in
theorem cursor_at {P Q : List I} {i : I} (h : P ++ i :: Q = S.order) :
    cursor S P = i := by
  have e := (cut_trace S h).2
  rw [List.length_cons,trace_cons] at e
  exact (List.cons.inj e).1

theorem prefix_flow {P Q : List I} (h : P ++ Q = S.order) (w : I → Bool) (v : X) :
    (S.circuit.perm w)^[P.length] (S.circuit.first,v) = (cursor S P,move S w P v) := by
  rw [S.follow,(cut_trace S h).1]
  rfl

open Current
variable [Fintype X]

theorem prefix_dead {P Q : List I} (h : P ++ Q = S.order) (w : I → Bool) (U : Finset X)
    (v : X) :
    (cursor S P,move S w P v) ∈ dead (S.circuit.perm w) (face S.circuit.first U) ↔
      v ∈ dead (turn S w) U := by
  rw [← prefix_flow S h,← slice_dead,in_slice]
  generalize P.length = k
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',dead_closed];exact ih

theorem reverse_dead {P Q : List I} (h : P ++ Q = S.order) (w : I → Bool) (U : Finset X)
    (v : X) :
    (cursor S P,v) ∈ dead (S.circuit.perm w) (face S.circuit.first U) ↔
      move S w P.reverse v ∈ dead (turn S w) U := by
  have e := move_back S w P.reverse v
  rw [List.reverse_reverse] at e
  rw [← prefix_dead S h,e]

end Gap.Sync

end PD3
