module

public import PD3.CrossTrack

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Crossing

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Crossing I X)


def touches : List I → X → ℝ
  | [], _ => 0
  | i::l, x => ind ((D.C₀.edge i).Touch x) +
    touches l (D.C₀.action (D.setting false) i x)

theorem touches_append (l r : List I) (x : X) :
    D.touches (l ++ r) x = D.touches l x +
      D.touches r (l.foldl (fun y i => D.C₀.action (D.setting false) i y) x) := by
  induction l generalizing x with
  | nil => simp [touches]
  | cons i l ih => rw [List.cons_append,touches,ih,touches,List.foldl_cons,add_assoc]

theorem touches_le (l : List I) (x : X) : D.touches l x ≤ l.length := by
  induction l generalizing x with
  | nil => simp [touches]
  | cons i l ih =>
    rw [touches,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm (l.length:ℝ)]
    exact add_le_add (ind_mem _).2 (ih _)

theorem quiet_touches (l : List I) (x : X) (h : ∀ i ∈ l, D.w i = false) :
    D.touches l x = (l.map fun i => ind ((D.C₀.edge i).Touch x)).sum := by
  induction l with
  | nil => simp [touches]
  | cons i l ih =>
    have r : D.setting false i = false := by simp [setting,blend,h i (by simp)]
    simp only [touches,List.map_cons,List.sum_cons,Circuit.action,r,Bool.false_eq_true,
      ↓reduceIte,Equiv.refl_apply]
    rw [ih fun j hj => h j (by simp [hj])]

def fires (l : List I) := (l.map fun i => ind (D.w i = true)).sum

omit [Fintype I] [Fintype X] [DecidableEq X] [DecidableEq I] in
theorem fires_nonneg (l : List I) : 0 ≤ D.fires l := by
  induction l with
  | nil => simp [fires]
  | cons i l ih => exact add_nonneg (ind_mem _).1 ih

omit [Fintype I] [Fintype X] [DecidableEq X] [DecidableEq I] in
theorem fires_pos (l : List I) (h : ∃ i ∈ l, D.w i = true) : 1 ≤ D.fires l := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    change 1 ≤ ind (D.w i = true) + D.fires l
    by_cases e : D.w i = true
    · rw [ind_true e]
      exact le_add_of_nonneg_right (D.fires_nonneg _)
    rw [ind_false e,zero_add]
    obtain ⟨j,hj,t⟩ := h
    exact ih ⟨j,(List.mem_cons.mp hj).resolve_left (fun k => e (k ▸ t)),t⟩

theorem sweep_touches {G : Ground X} {l : List I} (g : G.Sweep D.C₀.edge l) (x : X) :
    D.touches l x ≤ 8 + G.edges.card * D.fires l := by
  by_cases h : ∃ i ∈ l, D.w i = true
  · refine (D.touches_le l x).trans ?_
    rw [g.length]
    exact le_add_of_nonneg_of_le (by norm_num) (le_mul_of_one_le_right
      (Nat.cast_nonneg _) (D.fires_pos l h))
  rw [D.quiet_touches l x (by simpa using h)]
  exact (g.touch x).trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (D.fires_nonneg _)))

theorem touches_bound {G : Ground X} (L : List (List I)) (g : ∀ l ∈ L, G.Sweep D.C₀.edge l)
    (x : X) : D.touches L.flatten x ≤ 8*L.length + G.edges.card * D.fires L.flatten := by
  induction L generalizing x with
  | nil => simp [touches,fires]
  | cons l L ih =>
    rw [List.flatten_cons,touches_append,List.length_cons,Nat.cast_add,Nat.cast_one,
      show D.fires (l ++ L.flatten) = D.fires l + D.fires L.flatten by simp [fires]]
    refine (add_le_add (D.sweep_touches (g l (by simp)) _)
      (ih (fun t ht => g t (by simp [ht])) _)).trans_eq ?_
    ring

theorem trace_price (q : ℝ) (u : I × X) (n : ℕ) :
    let l := trace D.C₀.next u.1 n
    (∑ j ∈ range n, D.price q ((D.perm false)^[j] u)) =
      2 * (l.map (fun i => ind (i = D.i₀))).sum + 2*q*D.touches l u.2 := by
  induction n generalizing u with
  | zero => simp [touches]
  | succ n ih =>
    obtain ⟨i,x⟩ := u
    simp only
    rw [sum_range_succ',iterate_zero_apply,trace_cons,List.map_cons,List.sum_cons,touches]
    simp only [iterate_succ_apply]
    rw [ih (D.perm false (i,x))]
    simp only [perm,price,Circuit.perm_mk]
    ring

theorem price_bound {G : Ground X} (L : List (List I)) (g : ∀ l ∈ L, G.Sweep D.C₀.edge l)
    (o : D.C.order = L.flatten) (x : X) {q : ℝ} (hq : 0 ≤ q) {s : ℝ}
    (b : L.length*q ≤ s) (m : (G.edges.card:ℝ)*q*D.fires D.C.order ≤ 1) :
    (∑ j ∈ range (Fintype.card I), D.price q (D.atStep x j)) ≤ 4 + 16*s := by
  have t : trace D.C₀.next D.i₀ (Fintype.card I) = D.C.order := D.C.first_tour
  simp only [atStep,trace_price,t]
  have h : D.C.order.toFinset = univ :=
    eq_univ_of_forall fun i => List.mem_toFinset.mpr (D.C.all i)
  rw [← List.sum_toFinset _ D.C.nodup,h,
    show ∑ i, ind (i = D.i₀) = 1 by simpa using sum_ind {D.i₀},o]
  rw [o] at m
  linarith only [mul_le_mul_of_nonneg_left (D.touches_bound L g x) hq,b,m]

end Crossing
end Gap

namespace Gap
namespace Crossing

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Crossing I X)


def calm (l : List I) (x : X) := ∀ i ∈ l, (D.C₀.edge i).Touch x → D.w i = false

def walls (l : List I) := univ.filter fun x => (D.i₀,x) ∈ D.read ∨ ¬ D.calm l x

theorem outside {l : List I} {x : X} (b : x ∉ D.walls l) :
    (D.i₀,x) ∉ D.read ∧ D.calm l x := by simpa [walls] using b

omit [Fintype X] [DecidableEq X] in
theorem prefix_trace {l m : List I} (a : D.C.order = l ++ m) :
    l = trace D.C₀.next D.i₀ l.length := by
  have g := D.C.length
  rw [a,List.length_append] at g
  have u : trace D.C₀.next D.i₀ (Fintype.card I) = l ++ m := D.C.first_tour.trans a
  rw [← g,trace_add] at u
  simpa using (congrArg (List.take l.length) u.symm)

omit [Fintype X] [DecidableEq X] in
theorem prefix_at {l m : List I} (a : D.C.order = l ++ m) {j : ℕ} (h : j < l.length) :
    D.C₀.next^[j] D.i₀ ∈ l := by
  rw [D.prefix_trace a,trace]
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩

theorem calm_start {l m : List I} (a : D.C.order = l ++ m) {x : X} (b : D.calm l x)
    {j : ℕ} (h : j ≤ l.length) :
    D.atStep x j = (D.C₀.next^[j] D.i₀,x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [D.at_next,ih (by omega),iterate_succ_apply']
    by_cases r : (D.C₀.edge (D.C₀.next^[j] D.i₀)).Touch x
    · have t := b _ (D.prefix_at a h) r
      simp [perm,Circuit.action,setting,blend,t]
    exact D.C₀.fixed _ _ _ r

theorem calm_rows {l m : List I} (a : D.C.order = l ++ m) {i : I} (g : i ∈ l)
    {x : X} (b : x ∉ D.walls l) :
    (i,x) ∉ D.read ∧ ∃ j < Fintype.card I,
      D.atStep x j = (i,x) ∧ D.atStep x (j+1) = (D.C₀.next i,x) := by
  obtain ⟨j,hj,rfl⟩ : ∃ j < l.length, D.C₀.next^[j] D.i₀ = i := by
    rw [D.prefix_trace a] at g
    simpa [trace,eq_comm] using g
  have z := D.C.length
  rw [a,List.length_append] at z
  have n : j < Fintype.card I := by omega
  obtain ⟨u,v⟩ := D.outside b
  have k := D.calm_start a v hj.le
  refine ⟨k ▸ D.track_free n u, j,n,k,?_⟩
  rw [D.calm_start a v hj,iterate_succ_apply']

theorem unasked {l m : List I} (a : D.C.order = l ++ m) {i : I} (g : i ∈ l)
    (b : (D.C₀.edge i).x ∉ D.walls l) (c : (D.C₀.edge i).y ∉ D.walls l) :
    i ∉ D.bits := by
  intro h
  obtain ⟨⟨k,z⟩,e,t⟩ := (Current.exposed_iff ..).mp h
  change (if (D.C₀.edge k).Touch z then some k else none) = some i at t
  split at t
  · obtain rfl := Option.some.inj t
    rcases (show (D.C₀.edge k).Touch z from ‹_›) with rfl|rfl
    · exact (D.calm_rows a g b).1 e
    exact (D.calm_rows a g c).1 e
  contradiction

theorem cross_price {l m : List I} (a : D.C.order = l ++ m) {i : I} (g : i ∈ l)
    (b : (D.C₀.edge i).x ∉ D.walls l) (c : (D.C₀.edge i).y ∉ D.walls l)
    {q : ℝ} (r : ∀ i, (D.p i).mass true = q) (u : q ≤ 1/2) :
    q*(D.h (D.C₀.next i,(D.C₀.edge i).y) - D.h (i,(D.C₀.edge i).x))^2 ≤ D.e (i,(D.C₀.edge i).x) := by
  have f : D.perm true (i,(D.C₀.edge i).x) = (D.C₀.next i,(D.C₀.edge i).y) := by
    simp [perm,Circuit.action,setting,blend,D.unasked a g b c]
  rw [D.e_eq r,f]
  exact le_add_of_nonneg_left (mul_nonneg (by linarith) (sq_nonneg _))

end Crossing
end Gap

end PD3
