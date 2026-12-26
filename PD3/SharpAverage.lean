module

public import PD3.SharpMask
public import PD3.WindTuning
public import PD3.SurveyDepth

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap
namespace Wind
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (S : Schedule I X) (p : I → Law Bool)
  {A U : Finset X} {x : X} {M : ℕ} {w : I → Bool}
  {G : Ground X} {N B J j R r d t : ℕ} (Z : Chart 3 N G)
  {K low q s δ : ℝ} {l tail : List I}
open Probe.Layout

def badFlags (V s δ low : ℝ) :=
  8*V * Real.exp (-(δ/low)/2) + V * Real.exp (-(32*s/low)/2)

theorem clear_roam (A : Finset X)
    (g : Probe.proper N B J j R r q) (top : Moving.Top N t)
    (L W : List (List I)) (a₁ : ∀ i ∈ L, G.Sweep S.edge i)
    (o : S.order = L.flatten) (a₂ : ∀ i ∈ W, G.Sweep S.edge i)
    (ord : S.order = W.flatten ++ tail) (ed : ∀ i, S.edge i ∈ G.edges)
    (u : L.length*q ≤ s) (v : δ ≤ W.length*q)
    (p₀ : 0 < low) (p₁ : low ≤ 1/2) (z : q ≤ low)
    (rates : ∀ i, (p i).mass true = q)
    (b : ball G x (2*d) ⊆ U) {F : Finset X} (f : Spans G d F)
    (y : F.Nonempty) (a : F ⊆ A) (m : r ≤ d) (dn : d ≤ N) (pos : 0 < d) :
    (joint p).prob (fun w => roam x U M (S.spatial w) ∧
      Disjoint (orbitIn univ (S.spatial w) x) A) ≤
    (8 * anchorLoss B j R r t (32*s/low) low / d) *
      (joint p).prob (fun w => roam x U M (S.spatial w)) +
      (joint p).prob (fun w => ¬visible S p Z B J R r q W.flatten x A w) +
      badFlags (vol X) s δ low := by
  have hq := g.2.2.2.2.2.2
  have sp : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg _) hq).trans u
  have hn : W.flatten.Nodup := (List.nodup_append.mp (ord ▸ S.nodup :
    (W.flatten ++ tail).Nodup)).1
  have k := (Flags.marks I q low).mono (fun h => masked_roam S p Z (M := M) A h g top
    ord ed (by positivity : 0 ≤ 32*s/low) p₀ p₁ b f y a m dn pos)
  have c := Flags.combine hq z p₀ (by linarith : low ≤ 1) p rates
  unfold Law.prob at *
  rw [Law.add,Law.add,Law.const_mul,c,c,c] at k
  exact k.trans (add_le_add le_rfl ((Flags.regular S hq p₀ z L W a₁ o a₂ hn u v).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Fine.edges_card G) (Real.exp_pos _).le) le_rfl)))

open Canopy Alarm
variable {k i n : ℕ} {u : ℝ} [Nonempty X]

include Z in
theorem average_roam (F : Finset X) (g : RangeOK B N J)
    (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ)
    (tp : Moving.Top N t)
    (level : offset P.n i ≤ J) (sz : 16 ≤ B^P.n)
    (edges : ∀ i, S.edge i ∈ G.edges)
    (L : List (List I)) (l : ∀ i ∈ L, G.Sweep S.edge i) (o : S.order = L.flatten)
    (rates : ∀ i, (p i).mass true = q) (hq : 0 < q) (v : q ≤ 1/128) (qd : q ≤ δ)
    (hp : 0 < low) (hb : low ≤ 1/2) (ql : q ≤ low) (hs : L.length*q ≤ s) (sl : s/2 ≤ L.length*q)
    (one : (S.circuit.deck p).OnePoint P.a (Sparse G B 2))
    (b : ball G x (2*d) ⊆ U) (f : Spans G d F) (y : F.Nonempty)
    (m : width B (B^P.n) i ≤ d) (dn : d ≤ N) :
    (chooseSet X (capacity P.a i/vol X)).E (fun A =>
      (joint p).prob (fun w => roam x U M (S.spatial w) ∧
        Disjoint (orbitIn univ (S.spatial w) x) (F ∪ A))) ≤
    (8 * anchorLoss B (offset P.n i) (B^P.n) (width B (B^P.n) i) t (32*s/low) low / d) *
      (joint p).prob (fun w => roam x U M (S.spatial w)) +
      depthCost B (B^P.n) N i ((u^104)^2) + badFlags (vol X) s δ low := by
  obtain ⟨ht,hd,ds,st,pc,lc⟩ := cost
  obtain ⟨W,y',⟨a,hm⟩,wl,wu⟩ := partial_sweeps S L l o hq qd (by linarith)
  have ht' (z : X) := (hot_price Z S p rates hq.le v L W l o
    ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 256)).trans st) y' wu z).trans lc
  have r := width_room g.base P.n i
  have pr : Probe.proper N B J (offset P.n i) (B^P.n) (width B (B^P.n) i) q :=
    ⟨g,P.ample,level,sz,r.1,r.2,hq.le⟩
  have ij : i ≤ J := by unfold offset at level; omega
  have pos : 0 < d := lt_of_lt_of_le (by decide) (sz.trans (r.1.trans m))
  have c (A : Finset X) := clear_roam S p Z (M := M) (F ∪ A) pr tp L W l o y' hm edges
    hs wl hp hb ql rates b f y subset_union_left m dn pos
  refine ((chooseSet X _).mono c).trans ?_
  rw [Law.add,Law.add,Law.const,Law.const]
  have e := survey_depth Z S p F x (fun _ => {root S x}) W.flatten (b := 1)
    (fun _ => (card_le_card inter_subset_right).trans_eq (card_singleton _))
    g P.a room ht ij dt edges one pc ht'
  rw [Law.prob,rateLaw,Law.pair_E] at e
  exact add_le_add (add_le_add le_rfl e) le_rfl

end Wind
end Gap

end PD3
