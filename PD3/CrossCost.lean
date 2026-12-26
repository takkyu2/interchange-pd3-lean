module

public import PD3.CrossHot

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
open Canopy Alarm
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  {G : Ground X} {N B J k n j R : ℕ} (Z : Chart 3 N G) {q d s t : ℝ}
  (C : Schedule I X) (p : I → Law Bool)

def pairMarks (r x : X) (_ : SampleSpace I X) := ({root C r, root C x} : Finset (I × X))

theorem pair_count (F : Finset X) (r x : X) (o : SampleSpace I X) :
    (Wind.survey C p (insert r F) x (pairMarks C r x) o).chosen.card ≤ 2 := by
  refine (card_le_card inter_subset_right).trans ?_
  unfold Wind.survey pairMarks
  exact (card_insert_le ..).trans (by simp)

/-- The region may be chosen after the clock bits are known. The same two
*full* observed arcs dominate all its possible choices. -/
theorem pair_cover (F U : Finset X) (r x : X) (o : SampleSpace I X) :
    (Crossing.mk C p (F ∪ o.1) U r x o.2).read ⊆
      (Wind.survey C p (insert r F) x (pairMarks C r x) o).hiddenRows := by
  let D := Crossing.mk C p (F ∪ o.1) U r x o.2
  let H := Wind.survey C p (insert r F) x (pairMarks C r x) o
  have e : H.P = D.P := by
    change pins C (insert r F ∪ o.1) x = pins C (insert r (F ∪ o.1)) x
    rw [insert_union]
  have a : H.chosen = ({D.o,D.y} : Finset (I × X)) := by
    change H.P ∩ ({D.o,D.y} : Finset (I × X)) = _
    rw [e,inter_eq_right]
    exact insert_subset D.source (singleton_subset_iff.mpr D.target)
  change D.read ⊆ Current.screen (D.C₀.perm D.w) H.P H.chosen
  rw [e,a]
  exact Current.pair_subset (show D.P ⊆ D.Q from subset_union_left) D.source

theorem pair_hazard (g : RangeOK B N J) (e : ∀ i, C.edge i ∈ G.edges)
    (r x : X) (F : Finset X) (l : List I) (p₀ : 0 ≤ q)
    (U : (I → Bool) → Finset X) (m : ℝ) :
    (rateLaw X p m).prob (fun o => x ∉ F ∪ o.1 ∧
      ¬Frequent G (reach B (B^n) j) (width B (B^n) j)
        ((Crossing.mk C p (F ∪ o.1) (U o.2) r x o.2).bad Z B J (B^n) l)) ≤
    (rateLaw X p m).prob (fun o =>
      ¬Frequent G (width B (B^n) j) (width B (B^n) j)
        (blocked Z B J (B^n)
          ((Wind.survey C p (insert r F) x (pairMarks C r x) o).cloud G (B^n) q l))) := by
  apply Law.prob_mono
  rintro o ⟨_,a⟩ b
  apply a
  intro T u z hz
  have span : Spans G (width B (B^n) j) T :=
    fun y hy i hi => u y hy i (hi.trans (width_le_reach ..))
  obtain ⟨y,c,d,h⟩ := b T span z hz
  refine ⟨y,c,d,fun k => h ?_⟩
  let D := Crossing.mk C p (F ∪ o.1) (U o.2) r x o.2
  obtain ⟨i,j',w⟩ := Crossing.bad_atom Z D g p₀ e l _ k
  refine ⟨i,j',shadow_of_atom Z (atom_mono Z w ?_)⟩
  apply union_subset_union _ (Subset.refl _)
  intro v hv
  exact (in_slice ..).mpr (pair_cover C p F (U o.2) r x o ((in_slice ..).mp hv))

end Gap

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap

open Canopy Alarm
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  {G : Ground X} {N B J k n j R : ℕ} (Z : Chart 3 N G) {q d s t : ℝ}
  (C : Schedule I X) (p : I → Law Bool)

set_option maxHeartbeats 550000 in
theorem cross_cost (g : RangeOK B N J) (b : Ample B) (h : B^n ≤ N)
    (edges : ∀ i, C.edge i ∈ G.edges)
    (L W : List (List I)) (l : ∀ i ∈ L, G.Sweep C.edge i) (o : C.order = L.flatten)
    (w : ∀ i ∈ W, G.Sweep C.edge i) {m : List I} (e : C.order = W.flatten ++ m)
    (u : ∀ i, (p i).mass true = q) (hq : 0 ≤ q) (v' : q ≤ 1/2)
    (hs : L.length*q ≤ s) (hd : 0 < d) (hw : d ≤ W.length*q)
    (r : 4*reach B (B^n) j < N) (src x : X) (ne : src ≠ x) (err a : ℝ)
    (F : Finset X) (U : (I → Bool) → Finset X)
    (y : ∀ w, ball G x (2*reach B (B^n) j) ⊆ U w)
    {b₀ : Coord 3} (z : ray Z b₀ (reach B (B^n) j) ⊆ F)
    (rate : (rateLaw X p a).prob (fun o => x ∉ F ∪ o.1 ∧
      ¬Frequent G (reach B (B^n) j) (width B (B^n) j)
        ((Crossing.mk C p (F ∪ o.1) (U o.2) src x o.2).bad Z B J (B^n) W.flatten)) ≤
        err)
    {H : (I → Bool) → ℝ} (weight : ∀ w, H w ∈ Set.Icc (0:ℝ) 1) :
    (chooseSet X (a/vol X)).E (fun A =>
      (joint p).E (fun w => H w * (Crossing.mk C p (F ∪ A) (U w) src x w).pay)) ≤
      penalty B n j s d * (joint p).E H + err +
        meshLoss G q (Fintype.card I) := by
  let bad := fun A v => x ∉ F ∪ A ∧ ¬Frequent G (reach B (B^n) j) (width B (B^n) j)
    ((Crossing.mk C p (F ∪ A) (U v) src x v).bad Z B J (B^n) W.flatten)
  have k (A : Finset X) :
      (joint p).E (fun w => H w * (Crossing.mk C p (F ∪ A) (U w) src x w).pay) ≤
      penalty B n j s d * (joint p).E H + (joint p).prob (bad A) +
        meshLoss G q (Fintype.card I) := by
    have d' := (joint p).mono_on (f := fun v => H v * (Crossing.mk C p (F ∪ A) (U v) src x v).pay)
      (g := fun v => penalty B n j s d * H v + ind (bad A v) +
        (G.edges.card:ℝ)*q*(C.order.map fun i => ind (v i = true)).sum) (fun v hv => by
        let D := Crossing.mk C p (F ∪ A) (U v) src x v
        have m₀ : 0 ≤ (G.edges.card:ℝ)*q*D.fires D.C.order :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hq) (D.fires_nonneg _)
        have u₀ := cross_mobile Z D hv ne g b h edges L W l o w e
          u hq v' hs hd hw r (y v) (z.trans subset_union_left)
        refine (mul_le_mul_of_nonneg_left u₀ (weight v).1).trans ?_
        rw [mul_add,mul_add,mul_comm (H v) (penalty ..)]
        exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left
          (ind_mem _).1 (weight v).2)) (mul_le_of_le_one_left m₀ (weight v).2))
    rw [Law.add,Law.add,Law.const_mul,Law.const_mul,fire_mean p u,C.length] at d'
    exact d'
  refine ((chooseSet X (a/vol X)).mono k).trans ?_
  rw [Law.add,Law.add,Law.const,Law.const]
  rw [Law.prob,rateLaw,Law.pair_E] at rate
  exact add_le_add (add_le_add le_rfl rate) le_rfl

end Gap

end PD3
