module

public import PD3.CyclePort

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


open Alarm
variable (C : Chart 3 N G) {q : ℝ} {s : X → X}

variable {D C} {Y : Finset (I × X)}

omit [Fintype X] in
theorem actual_step (D : Probe I X) (e : ∀ i, D.C₀.edge i ∈ G.edges)
    (z : I × X) (x : X) :
    G.dist x z.2 ≤ G.dist x (D.truePerm z).2 + 1 ∧
      G.dist x (D.truePerm z).2 ≤ G.dist x z.2 + 1 := by
  obtain ⟨i,y⟩ := z
  change G.dist x y ≤ G.dist x (D.C₀.action D.w i y) + 1 ∧
    G.dist x (D.C₀.action D.w i y) ≤ G.dist x y + 1
  by_cases b : (D.C₀.edge i).Touch y
  · rcases b with rfl|rfl <;> cases d : D.w i
    · simp [Circuit.action,d]
    · simpa [Circuit.action,d] using G.step x _ (e i)
    · simp [Circuit.action,d]
    · simpa [Circuit.action,d,and_comm] using G.step x _ (e i)
  have t : D.C₀.action D.w i y = y := congrArg Prod.snd (D.C₀.fixed D.w i y b)
  simp [t]

theorem cycle_spans (C : Chart 3 N G) (t : Cycle D.truePerm Y)
    (e : ∀ i, D.C.edge i ∈ G.edges)
    {z w : I × X} (u : z ∈ Y) (v : w ∈ Y) (b : 2*r < G.dist z.2 w.2) :
    Spans G r (Y.image Prod.snd) := by
  intro x hx k hk
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  by_contra! f
  have away (a : I × X) (h : a ∈ Y) : G.dist y.2 a.2 ≠ k := f _ (mem_image_of_mem _ h)
  let Z := Y.filter (fun a => G.dist y.2 a.2 < k)
  have p : Closed D.truePerm Z := by
    intro a
    simp only [Z,mem_filter,t.1 a]
    refine and_congr_right fun m => ?_
    have l := away _ m
    have n := away _ ((t.1 a).mpr m)
    have g := D.actual_step e a y.2
    omega
  have m := away _ hy
  have eq := t.2.2 Z (filter_subset _ _) p ⟨y,mem_filter.mpr
    ⟨hy,by rw [G.self] at m ⊢; omega⟩⟩
  have q (a : I × X) (h : a ∈ Y) : G.dist y.2 a.2 ≤ r :=
    ((mem_filter.mp (eq.symm ▸ h : a ∈ Z)).2.le.trans hk)
  exact (not_le_of_gt b) (by simpa only [two_mul] using C.across (q _ u) (q _ v))

theorem Window.large_contact (v : D.Window G l h K low)
    (a : D.Layout C B J j R r q l s) (t : Cycle D.truePerm Y)
    {z w : I × X} (u : z ∈ Y) (k : w ∈ Y) (b : 2*r < G.dist z.2 w.2) :
    ∃ i, h i = true ∧ D.w i = false ∧
      (((i,(D.C.edge i).x) ∈ Y ∧ (i,(D.C.edge i).y) ∉ D.unmarked) ∨
       ((i,(D.C.edge i).y) ∈ Y ∧ (i,(D.C.edge i).x) ∉ D.unmarked)) := by
  obtain ⟨x,g,_,f⟩ := a.avoid _ (cycle_spans C t v.edges u k b)
    z.2 (mem_image_of_mem _ u)
  obtain ⟨y,m,rfl⟩ := mem_image.mp g
  exact v.contact a t.1 m f

end Probe
end Gap

end PD3
