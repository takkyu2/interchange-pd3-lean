module

public import PD3.SurveyIdle

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Survey
open Current Current.Damped Probe
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Survey I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}

open Alarm
variable (C : Chart 3 N G) {q : ℝ}

def cloud (G : Ground X) (R : ℕ) (q : ℝ) (l : List I) :=
  slice D.i₀ D.hiddenRows ∪ hot G R q D.C l D.w

theorem cloud_large (G : Ground X) (R : ℕ) (q : ℝ) (l : List I) :
    D.holes l ⊆ D.cloud G R q l := by
  intro x hx
  rcases (mem_filter.mp hx).2 with h|h
  · exact mem_union_left _ (by simpa [slice] using h)
  unfold calm at h
  push Not at h
  obtain ⟨i,hi,d,b⟩ := h
  exact mem_union_right _ (hot_iff.mpr ⟨x,mem_ball.mpr
    ((G.self x).trans_le (Nat.zero_le _)),Or.inr ⟨i,hi,d,Bool.eq_true_of_not_eq_false b⟩⟩)

theorem safe_leg (g : RangeOK B N J) (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges)
    {z : I × X} (b : ¬blocked C B J R (D.cloud G R q l) z.2) (t : z ∉ D.hiddenRows) :
    ∃ y ∉ D.holes l, ∃ k < Fintype.card I,
      D.truePerm^[k] (D.i₀,y) = z ∧
      ∀ i ≤ k, G.dist z.2 (D.truePerm^[i] (D.i₀,y)).2 ≤ R := by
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
  refine ⟨y,?_,k,hk,p,d⟩
  have o : (D.i₀,y) ∉ D.hiddenRows := by rw [← D.hidden_leg _ hk,p]; exact t
  have s : G.dist z.2 y ≤ R := d 0 (Nat.zero_le _)
  have c : D.calm l y := fun i j h => Bool.eq_false_iff.mpr fun w =>
    f ⟨y,mem_ball.mpr ((C.triangle r s).trans (by omega)),Or.inr ⟨i,j,h,w⟩⟩
  exact fun e => ((mem_filter.mp e).2.resolve_left o) c

end Survey
end Gap

end PD3
