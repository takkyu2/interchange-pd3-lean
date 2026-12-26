module

public import PD3.MatchCursor

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Sync

open Toth34 Toth34.Readers Toth34.Route
variable {I X : Type} [Fintype I] [DecidableEq I] (S : Schedule I X)
  {h : I → Bool} {f : I → ℝ} {P L Q : List I} {i : I}

def earlier (i : I) := S.order.take (S.order.idxOf i)

omit [Fintype I] in
theorem earlier_eq (e : P ++ i::Q = S.order) : earlier S i = P := by
  have k := List.nodup_append.mp (show (P ++ i::Q).Nodup by rw [e];exact S.nodup)
  have a : i ∉ P := fun a => k.2.2 _ a _ (List.mem_cons_self ..) rfl
  rw [earlier,← e,List.idxOf_append_of_notMem a,List.idxOf_cons_self]
  simp

omit [Fintype I] in
theorem earlier_spec (i : I) : ∃ Q, earlier S i ++ i::Q = S.order := by
  obtain ⟨P,Q,e⟩ := List.append_of_mem (S.all i)
  exact ⟨Q,by rw [earlier_eq S e.symm,e]⟩

def hits (h : I → Bool) (L : List I) := (L.filter h).length

def stamp (h : I → Bool) (i : I) := hits h (earlier S i)

def Still (h : I → Bool) (f : I → ℝ) :=
  ∀ i, h i ≠ true → f i = f (S.circuit.next i)

omit [Fintype I] [DecidableEq I] in
theorem hits_append (h : I → Bool) (P L : List I) :
    hits h (P ++ L) = hits h P + hits h L := by
  simp [hits]

omit [Fintype I] [DecidableEq I] in
theorem hits_none (h : I → Bool) (P : List I) (k : ∀ i ∈ P, h i ≠ true) :
    hits h P = 0 := by
  rw [hits,List.length_eq_zero_iff]
  exact List.filter_eq_nil_iff.mpr k

theorem hits_prefix (b : Still S h f) (a : (P ++ L).IsPrefix S.order)
    (e : hits h P = hits h (P ++ L)) : f (cursor S P) = f (cursor S (P ++ L)) := by
  rw [hits_append] at e
  have q : hits h L = 0 := by omega
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L i ih =>
    have u : h i ≠ true := by
      intro g
      simp [hits,g] at q
    have v : hits h L = 0 := by rwa [hits_append,hits_none h [i] (by simpa using u),
      add_zero] at q
    rw [← List.append_assoc] at a ⊢
    have y := (List.prefix_append (P ++ L) [i]).trans a
    refine (ih y (by rw [v,add_zero]) v).trans ?_
    obtain ⟨Q,m⟩ := a
    rw [List.append_assoc,List.singleton_append] at m
    rw [cursor_step,cursor_at S m]
    exact b i u

theorem hits_equal (b : Still S h f) (a : P.IsPrefix S.order)
    (d : Q.IsPrefix S.order) (e : hits h P = hits h Q) :
    f (cursor S P) = f (cursor S Q) := by
  rcases List.prefix_or_prefix_of_prefix a d with ⟨L,rfl⟩|⟨L,rfl⟩
  · exact hits_prefix S b d e
  exact (hits_prefix S b a e.symm).symm

def record (h : I → Bool) (f : I → ℝ) (k : ℕ) :=
  if p : ∃ P : List I, P.IsPrefix S.order ∧ hits h P = k then f (cursor S p.choose)
  else 0

theorem record_prefix (b : Still S h f) (a : P.IsPrefix S.order) :
    record S h f (hits h P) = f (cursor S P) := by
  have p : ∃ L : List I, L.IsPrefix S.order ∧ hits h L = hits h P := ⟨P,a,rfl⟩
  rw [record,dite_eq_left p]
  exact hits_equal S b p.choose_spec.1 a p.choose_spec.2

theorem record_zero (b : Still S h f) :
    record S h f 0 = f S.circuit.first :=
  record_prefix S b List.nil_prefix

theorem record_closed (b : Still S h f) :
    record S h f (hits h S.order) = record S h f 0 := by
  rw [record_prefix S b (List.prefix_refl _),cursor_end,record_zero S b]

theorem first_stamp (h : I → Bool) : stamp S h S.circuit.first = 0 := by
  obtain ⟨i,Q,e⟩ := List.exists_cons_of_ne_nil
    (show S.order ≠ [] by have := S.nonempty; rintro u; simp [u] at this)
  have k : [] ++ i::Q = S.order := e.symm
  have f : S.circuit.first = i := cursor_at S k
  rw [f,stamp,earlier_eq S k]
  rfl

theorem stamp_value {F : ℕ → ℝ} (b : F (hits h S.order) = F 0) (a : P.IsPrefix S.order) :
    F (stamp S h (cursor S P)) = F (hits h P) := by
  obtain ⟨Q,e⟩ := a
  cases Q with
  | nil =>
    rw [List.append_nil] at e
    rw [e,cursor_end,first_stamp,b]
  | cons i Q =>
    rw [cursor_at S e,stamp,earlier_eq S e]

theorem stamp_next {F : ℕ → ℝ} (b : F (hits h S.order) = F 0) (i : I) :
    F (stamp S h (S.circuit.next i)) =
    F (stamp S h i + if h i then 1 else 0) := by
  obtain ⟨Q,e⟩ := earlier_spec S i
  have k : (earlier S i ++ [i]).IsPrefix S.order :=
    ⟨Q,by rw [List.append_assoc,List.singleton_append,e]⟩
  have r := stamp_value S b k
  rw [cursor_step,cursor_at S e,hits_append] at r
  cases u : h i <;> simpa [stamp,hits,u] using r

theorem record_read (b : Still S h f) (i : I) :
    record S h f (stamp S h i) = f i := by
  obtain ⟨Q,e⟩ := earlier_spec S i
  rw [stamp,record_prefix S b (show (earlier S i).IsPrefix S.order from ⟨_,e⟩),cursor_at S e]

theorem record_after (b : Still S h f) (e : h i = true) :
    record S h f (stamp S h i + 1) = f (S.circuit.next i) := by
  have u := stamp_next S (record_closed S b) i
  rw [ite_eq_left e,record_read S b] at u
  exact u.symm

theorem stamp_same {F : ℕ → ℝ} (b : F (hits h S.order) = F 0) (e : h i ≠ true) :
    F (stamp S h i) = F (stamp S h (S.circuit.next i)) := by
  rw [stamp_next S b,ite_eq_right e,add_zero]

end Gap.Sync

end PD3
