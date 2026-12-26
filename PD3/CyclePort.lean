module

public import PD3.SixSites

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

theorem backward_calm (g : RangeOK B N J) (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges)
    {z : I × X} (b : ¬blocked C B J R (D.cloud G R q l) z.2) :
    ∃ y, D.calm l y ∧ G.dist z.2 y ≤ R ∧ ∃ k : ℕ, D.truePerm^[k] (D.i₀,y) = z := by
  obtain ⟨y,k,hk,p⟩ := D.actual_onto z
  have u : ¬red C B J R (D.cloud G R q l) z.2 := by
    rintro ⟨i,m,c⟩
    exact b (blocked_of_atom C rfl m c)
  obtain ⟨x,hx,m⟩ := green_site C g u
  have f : ¬hotAt G R q D.C l D.w x := fun c => m (mem_union_right _ (hot_iff.mpr c))
  have r := mem_ball.mp hx
  rw [C.symm] at r
  have d : ∀ i ≤ k, G.dist z.2 (D.truePerm^[i] (D.i₀,y)).2 ≤ R := by
    intro i hi
    by_contra! w
    exact f ⟨z.2,mem_ball.mpr (by omega),Or.inl (D.backward_fast a e hk
      (congrArg Prod.snd p) ⟨i,hi,w⟩)⟩
  have s : G.dist z.2 y ≤ R := d 0 (Nat.zero_le _)
  have c : D.calm l y := fun i j h => Bool.eq_false_iff.mpr fun w =>
    f ⟨y,mem_ball.mpr ((C.triangle r s).trans (by omega)),Or.inr ⟨i,j,h,w⟩⟩
  exact ⟨y,c,s,k,p⟩

omit [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I] in
theorem closed_iterate {S : Type*} {π : Equiv.Perm S} {Y : Finset S}
    (g : Closed π Y) (z : S) (k : ℕ) : π^[k] z ∈ Y ↔ z ∈ Y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',g,ih]

variable {D C} {Y : Finset (I × X)}

theorem Window.contact (v : D.Window G l h K low)
    (a : D.Layout C B J j R r q l s) (t : Closed D.truePerm Y)
    {z : I × X} (m : z ∈ Y) (b : ¬blocked C B J R (D.cloud G R q l) z.2) :
    ∃ i, h i = true ∧ D.w i = false ∧
      (((i,(D.C.edge i).x) ∈ Y ∧ (i,(D.C.edge i).y) ∉ D.unmarked) ∨
       ((i,(D.C.edge i).y) ∈ Y ∧ (i,(D.C.edge i).x) ∉ D.unmarked)) := by
  obtain ⟨y,c,d,k,e⟩ := D.backward_calm C a.scales a.positive v.edges b
  obtain ⟨x,n,o,f,g⟩ := free_neighbour C a.scales b d
  obtain ⟨u,w⟩ := D.hole_free (l := l) (x := x)
    (fun t => n (D.cloud_large G R q l t))
  obtain ⟨i,hi,he,j⟩ := v.complete.1 _ f
  obtain ⟨l',l₀⟩ := v.order
  obtain ⟨p,hp,hj⟩ : ∃ p < l.length, D.C₀.next^[p] D.i₀ = i := by
    rw [D.prefix_trace l₀] at hi
    simpa [trace] using hi
  have r : (i,y) ∈ Y := by
    rw [← hj,← D.calm_true l₀ c hp.le,closed_iterate t,← closed_iterate t _ k,e]
    exact m
  have r' : (i,x) ∉ D.unmarked := by
    rw [← hj,← D.calm_true l₀ w hp.le,D.same_dead]
    exact u
  refine ⟨i,j,c i hi ?_,?_⟩
  · change (D.C.edge i).Touch y
    rw [he]
    exact g.elim (fun p => .inl p.1.symm) (fun p => .inr p.1.symm)
  rw [he]
  rcases g with ⟨g₁,g₂⟩|⟨g₁,g₂⟩
  · exact .inl (by rw [g₁,g₂]; exact ⟨r,r'⟩)
  exact .inr (by rw [g₁,g₂]; exact ⟨r,r'⟩)

end Probe
end Gap

end PD3
