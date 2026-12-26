module

public import PD3.PortRails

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

open Current
variable (D : Probe I X) {ψ : X → X} {Z : Finset X} {l m : List I}
  {h : I → Bool} {K q : ℝ} {u : I × X → ℝ} {z : I × X}

def fringeAt (G : Ground X) (R : ℕ) (F : Finset X) (x : X) :=
  ∃ y ∈ ball G x (R+16), y ∈ F

def fringe (G : Ground X) (R : ℕ) (F : Finset X) :=
  univ.filter (fringeAt G R F)

omit [DecidableEq X] in
theorem fringe_self (G : Ground X) (R : ℕ) (F : Finset X) :
    F ⊆ fringe G R F := fun x t =>
  mem_filter.mpr ⟨mem_univ _,x,mem_ball.mpr ((G.self _).trans_le (Nat.zero_le _)),t⟩

def shield (G : Ground X) (S : Schedule I X) (l : List I) (K q : ℝ) (R : ℕ)
    (P : Finset X) (h w : I → Bool) :=
  silent S P w ∪ (Alarm.hot G R q S l w ∪ fringe G R (failed G S l K h))

theorem walls_shield (G : Ground X) (S : Schedule I X) (l : List I) (K q : ℝ) (R : ℕ)
    (P : Finset X) (h w : I → Bool) :
    walls G S l K P h w ⊆ shield G S l K q R P h w := by
  apply union_subset_union Subset.rfl
  apply union_subset_union _ (fringe_self ..)
  intro x hx
  exact Alarm.hot_iff.mpr ⟨x,mem_ball.mpr ((G.self x).trans_le (Nat.zero_le _)),
    Or.inr (mem_filter.mp hx).2⟩

def barriers (G : Ground X) (l : List I) (K : ℝ) (h : I → Bool) :=
  walls G D.C l K (insert D.x D.A) h D.w

def canopy (G : Ground X) (l : List I) (K q : ℝ) (R : ℕ) (h : I → Bool) :=
  shield G D.C l K q R (insert D.x D.A) h D.w

theorem roof (G : Ground X) (l : List I) (K q : ℝ) (R : ℕ) (h : I → Bool) :
    barriers D G l K h ⊆ canopy D G l K q R h := walls_shield ..

theorem safe_foot (g : RangeOK B N J) (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges)
    (b : ¬blocked C B J R (canopy D G l K q R h) z.2) (t : z ∉ D.unmarked) :
    ∃ y ∉ barriers D G l K h, ∃ k < Fintype.card I,
      D.truePerm^[k] (D.i₀,y) = z ∧
      ∀ i ≤ k, G.dist z.2 (D.truePerm^[i] (D.i₀,y)).2 ≤ R := by
  have f : D.cloud G R q l ⊆ canopy D G l K q R h :=
    union_subset_union Subset.rfl subset_union_left
  have w : ¬Alarm.red C B J R (canopy D G l K q R h) z.2 := by
    rintro ⟨i,k,u⟩
    exact b (blocked_of_atom C rfl k u)
  obtain ⟨x,hx,hz⟩ := Alarm.green_site C g w
  obtain ⟨y,m,k,d,n,v⟩ := D.safe_leg C g a e (fun l => b (blocked_mono C f l)) t
  refine ⟨y,?_,k,d,n,v⟩
  have j : G.dist z.2 y ≤ R := v 0 (Nat.zero_le _)
  have i : G.dist x z.2 ≤ 16 := (C.symm ..).trans_le (mem_ball.mp hx)
  have u : y ∈ ball G x (R+16) := mem_ball.mpr ((C.triangle i j).trans (by omega))
  intro l₀
  rcases mem_union.mp l₀ with w|w
  · exact (D.hole_free m).1 ((in_slice ..).mp w)
  rcases mem_union.mp w with w|w
  · exact hz (mem_union_right _ (mem_union_left _ (Alarm.hot_iff.mpr
      ⟨y,u,Or.inr (mem_filter.mp w).2⟩)))
  exact hz (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,y,u,w⟩)))


def visitFree (C : Chart 3 N G) (B J R : ℕ) (Z : Finset X) (z : I × X) :=
  ¬blocked C B J R Z z.2

theorem before_exit (e : ∀ i, D.C.edge i ∈ G.edges)
    (w : accessible C B J i R O Z ψ z.2) (n : ℕ)
    (b : ∀ t < n, ¬visitFree C B J R Z (D.truePerm^[t] z)) :
    ∀ t ≤ n, G.dist z.2 (D.truePerm^[t] z).2 ≤ 2*width B R i+1 := by
  let f := fun k => (D.truePerm^[k] z).2
  have s (x : X) (k : ℕ) :
      G.dist x (f k) ≤ G.dist x (f (k+1))+1 ∧ G.dist x (f (k+1)) ≤ G.dist x (f k)+1 := by
    unfold f
    rw [iterate_succ_apply']
    exact D.true_step e _ x
  rintro (_|t) u
  · exact (G.self z.2).trans_le (Nat.zero_le _)
  suffices G.dist z.2 (f t) ≤ 2*width B R i from (s z.2 t).2.trans (by omega)
  by_contra! h
  have p := Probe.span_list C f s t (r := width B R i) h
  obtain ⟨v,hv,_,v₁⟩ := w.1 _ p (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩)
  obtain ⟨k,k₀,rfl⟩ := mem_image.mp hv
  exact b k (by have := mem_range.mp k₀; omega) v₁

theorem trapped (e : ∀ i, D.C.edge i ∈ G.edges)
    (w : accessible C B J i R O Z ψ z.2)
    (b : ¬∃ t, visitFree C B J R Z (D.truePerm^[t] z)) (t : ℕ) :
    G.dist z.2 (D.truePerm^[t] z).2 ≤ 2*width B R i+1 :=
  before_exit C D e w t (fun k _ h => b ⟨k,h⟩) t le_rfl


end Conduct
end Gap

end PD3
