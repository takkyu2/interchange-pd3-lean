module

public import PD3.Touches

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers
open Toth34.Route Toth34.Grid
namespace Gap
namespace Probe

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X)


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
    simpa [trace] using g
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

end Probe
end Gap

end PD3
