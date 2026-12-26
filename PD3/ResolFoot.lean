module

public import PD3.ResolAffine
public import PD3.LegFull
public import PD3.CycleSpan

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


open Current.Resol

open Current.PeriodFlow Alarm

variable {D} {Y : Finset (I × X)} {w : I → Bool} {a : X} {O T : ℕ}

def footprint (Y : Finset (I × X)) := Y.image Prod.snd

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem sites_at_least {U : Finset X} {x : X} (t : Spans G r U) (h : x ∈ U) :
    r < U.card := by
  have d : range (r+1) ⊆ U.image (G.dist x) := by
    intro k hk
    exact mem_image.mpr (t x h k (Nat.le_of_lt_succ (mem_range.mp hk)))
  have s := (card_le_card d).trans card_image_le
  rwa [card_range] at s

omit [Fintype X] in
theorem move_fires (z : I × X) (h : (D.truePerm z).2 ≠ z.2) :
    (D.C.edge z.1).Touch z.2 ∧ D.w z.1 = true := by
  obtain ⟨i,x⟩ := z
  constructor
  · by_contra c
    have v := congrArg Prod.snd (D.C₀.fixed D.w i x c)
    exact h v
  by_contra c
  exact h (by simp [truePerm,Circuit.action,c])

omit [Fintype X] in
theorem cover_moves (t : Cycle D.truePerm Y) (h : 1 < (footprint Y).card) :
    footprint Y ⊆ (Y.filter fun z =>
      (D.C.edge z.1).Touch z.2 ∧ D.w z.1 = true).image Prod.snd := by
  intro a ha
  let U := Y.filter fun z => z.2 = a
  obtain ⟨x,hx,m⟩ := mem_image.mp ha
  have v : ¬ Closed D.truePerm U := by
    intro y
    have e := t.2.2 U (filter_subset _ _) y ⟨x,mem_filter.mpr ⟨hx,m⟩⟩
    have b : footprint Y ⊆ {a} := by
      intro u hu
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
      exact mem_singleton.mpr (mem_filter.mp (show z ∈ U from e.symm ▸ hz)).2
    exact h.not_ge (by simpa using card_le_card b)
  obtain ⟨z,hz,c⟩ := exit_of_failure v
  obtain ⟨j,k⟩ := mem_filter.mp hz
  exact mem_image.mpr ⟨z,mem_filter.mpr ⟨j,move_fires z (fun q =>
    c (mem_filter.mpr ⟨(t.1 _).mpr j,q.trans k⟩))⟩,k⟩

theorem footprint_cost (t : Cycle D.truePerm Y) (h : 1 < (footprint Y).card) :
    ((footprint Y).card:ℝ) ≤ ∑ x ∈ slice D.i₀ Y, Leg.count D.C D.w D.C.order x := by
  have b := (card_le_card (cover_moves t h)).trans card_image_le
  have u : ((footprint Y).card:ℝ) ≤ ∑ z ∈ Y, Leg.jump D.C D.w z := by
    simp only [Leg.jump,Flags.sum_mark]
    exact Nat.cast_le.mpr b
  rw [block_closed D.C D.w t.1] at u
  simpa only [Leg.block_jump] using u


theorem lost_event (C : Chart 3 N G) (edge : ∀ i, D.C.edge i ∈ G.edges)
    (v : H+2*r ≤ O) (n : ¬ D.sheltered G a H O w) :
    ∃ Y ∈ D.loopsAt w, r < (footprint Y).card ∧ ∃ y ∈ footprint Y, G.dist a y ≤ H := by
  unfold sheltered at n
  push Not at n
  obtain ⟨Z,m,z,hz,t,y,hy,b⟩ := n
  have d : 2*r < G.dist z.2 y.2 := by
    by_contra! u
    exact b.not_ge ((C.triangle t u).trans v)
  have h := cycle_spans (D := D.wired w) C (internal_iff.mp m).2 edge hz hy d
  have f : z.2 ∈ footprint Z := mem_image_of_mem _ hz
  exact ⟨Z,m,sites_at_least h f,z.2,f,t⟩



def wide (r : ℕ) (Y : Finset (I × X)) := ind (r < (footprint Y).card)

theorem exposure (C : Chart 3 N G) (edge : ∀ i, D.C.edge i ∈ G.edges)
    (v : H+2*r ≤ O) (w : I → Bool) :
    (∑ a, ind (¬ D.sheltered G a H O w)) ≤
      rateVolume H * ∑ Y ∈ D.loopsAt w, wide r Y * ((footprint Y).card:ℝ) := by
  let U (x : X) (Y : Finset (I × X)) := wide r Y * ind (x ∈ footprint Y)
  let F (x : X) := ∑ Y ∈ D.loopsAt w, U x Y
  have t (x : X) (Y : Finset (I × X)) (_ : Y ∈ D.loopsAt w) : 0 ≤ U x Y :=
    mul_nonneg (ind_mem _).1 (ind_mem _).1
  have h (x : X) (_ : x ∈ univ) : 0 ≤ F x := sum_nonneg (t x)
  have y (a) (_ : a ∈ univ) :
      ind (¬ D.sheltered G a H O w) ≤ ∑ x ∈ ball G a H, F x := by
    by_cases c : D.sheltered G a H O w
    · rw [ind_false (not_not.mpr c)]
      exact sum_nonneg fun _ _ => h _ (mem_univ _)
    obtain ⟨Y,m,z,x,i,k⟩ := lost_event C edge v c
    refine le_trans ?_ (single_le_sum (fun j _ => h j (mem_univ _)) (mem_ball.mpr k))
    refine le_trans ?_ (single_le_sum (t x) m)
    unfold U
    rw [wide,ind_true c,ind_true z,ind_true i,mul_one]
  refine (sum_le_sum y).trans ((mass_in_balls C H F (fun x => h x (mem_univ _))).trans_eq ?_)
  unfold F U
  rw [sum_comm]
  simp only [← mul_sum,Flags.sum_mark,filter_mem_eq_inter,univ_inter]


end Probe
end Gap

end PD3
