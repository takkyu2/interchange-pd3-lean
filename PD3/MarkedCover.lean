module

public import PD3.CompoundPrice

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J j k r R : ℕ} (C : Chart 3 N G) {q : ℝ}


open Canopy

omit [DecidableEq X] in
theorem cube_inj {u : Coord 3} (b : 32 < N) :
    Set.InjOn C.proj ↑(cube u 16) := by
  intro x hx y hy e
  exact C.short (show 16 + 16 < N by omega)
    ((in_cube.mp hx).symm.tri (in_cube.mp hy)) e

theorem local_atom (b : 32 < N) {x : X} {O : Finset X} (h : ball G x 16 ⊆ O) :
    atom C B R 0 x O := by
  let S := (cube (C.root x) 16).image C.proj
  have d : 6 ≤ S.card := by
    unfold S
    rw [card_image_of_injOn (cube_inj C b),cube_card]
    decide
  obtain ⟨T,u,e⟩ := exists_subset_card_eq d
  refine ⟨C.root x,?_,T,mem_powersetCard.mpr ⟨u,e⟩,u.trans ?_⟩
  · simp only [Chart.checkAt,pow_zero,down_one,in_cube]
    exact Close.refl _ _
  intro y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  apply h
  exact mem_ball.mpr (by simpa [C.repr] using C.project (in_cube.mp hv))

variable (D : Probe I X)

def expanded (G : Ground X) (R : ℕ) (q : ℝ) (l : List I) :=
  slice D.i₀ D.read ∪ hot G R q D.C l D.w

theorem walls_sub (l : List I) : D.walls l ⊆ expanded D G R q l := by
  intro x hx
  rcases (mem_filter.mp hx).2 with u|u
  · exact mem_union_left _ ((in_slice ..).mpr u)
  exact mem_union_right _ (hot_iff.mpr
    ⟨x,mem_ball.mpr ((G.self x).trans_le (Nat.zero_le _)),Or.inr (warm D u)⟩)

theorem bad_atom (g : RangeOK B N J) (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges)
    (l : List I) (x : X) (b : D.bad C B J R l x) :
    ∃ k ≤ J, atom C B R k x (expanded D G R q l) := by
  rcases b with u|u
  · obtain ⟨k,hk,h⟩ := obstacle_atom C u
    exact ⟨k,hk,atom_mono C h (walls_sub D _)⟩
  have r := g.atScale (Nat.zero_le _)
  rw [pow_zero,mul_one] at r
  exact ⟨0,Nat.zero_le _,local_atom C (by omega)
    ((danger C D a e u).trans subset_union_right)⟩

/-- Upper bound for the exceptional geometry of the actual switched
schedule. Only the sparse test and localized clock probabilities enter. -/
theorem cover_estimate (S : Schedule I X) (p : I → Law Bool) (l : List I)
    (x : X) (F U : Finset X) (m : ℝ) (g : RangeOK B N J) {t : ℝ}
    (h : 2 ≤ t) (hj : j ≤ J) (k : width B (B^r) j ≤ R)
    (e : ∀ i, S.edge i ∈ G.edges) (p₀ : 0 ≤ q)
    (price : priceFactor B * ((B^r:ℕ):ℝ)^3 * ((1/t)^90)^6 ≤ 1/2)
    (small : ∀ T, Sparse G B 2 T →
      (rateLaw X p m).prob (fun o => x ∉ F ∪ o.1 ∧ T ⊆ obstacles S F U x o) ≤
        (2*(1/t^104))^(T.card-1))
    (hot' : ∀ y, (joint p).prob (fun w => y ∈ hot G (B^r) q S l w) ≤
      ((1/t)^1000)^(6*2^(r+1))) :
    (rateLaw X p m).prob (fun o => x ∉ F ∪ o.1 ∧
      ¬Frequent G R (width B (B^r) j)
        ((Probe.mk S p (F ∪ o.1) U x o.2).bad C B J (B^r) l)) ≤
      failureCost X J j (t^103) := by
  let good (o : SampleSpace I X) := x ∉ F ∪ o.1
  let H (o : SampleSpace I X) := hot G (B^r) q S l o.2
  have tp : 0 < t := by linarith
  have u (T) (hT : Sparse G B 2 T) :
      (rateLaw X p m).prob (fun o => T ⊆ H o) ≤ ((1/t)^1000)^T.card := by
    rw [Law.prob,rateLaw,Law.pair_E]
    simp only [H,Law.const]
    exact hot_sparse C p g.base e (by positivity)
      (pow_le_one₀ (by positivity) ((div_le_one tp).mpr (by linarith))) hot' hT
  have a := joint_price (rateLaw X p m) good (obstacles S F U x) H h small u
  have bp : 0 < B := by linarith [g.base]
  refine outer_risk C _ _ _ g (pow_pos bp r) hj k (by positivity) (by positivity) price a _ ?_
  intro o _
  exact bad_atom C (Probe.mk S p (F ∪ o.1) U x o.2) g p₀ e l

end Alarm
end Gap

end PD3
