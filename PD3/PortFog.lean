module

public import PD3.PortRates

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

open Alarm (separated_subset split_events sparse_part)
variable {S : Schedule I X} {F : (I → Bool) → Finset X} {q t K d s M : ℝ}
  {l m : List I} (P : I → Law Bool)

open Wind
variable [Nonempty X]
include C in
theorem shield_price (g : RangeOK B N J) (A : Levels) (room : Room A J k) (f : 2 ≤ t)
    (dt : A.δ = 1/t^104) (cap : capacity A j ≤ M) (hv : M ≤ vol X)
    (hq : 0 ≤ q) (hp : 0 < p) (b : q ≤ p) (c : p ≤ 1/128)
    (e : ∀ i, S.edge i ∈ G.edges) (un : ∀ i, (P i).mass true = q)
    (one : (S.circuit.deck P).OnePoint A (Sparse G B 2))
    (D W : List (List I)) (l₀ : ∀ i ∈ D, G.Sweep S.edge i)
    (o : S.order = D.flatten) (w : ∀ i ∈ W, G.Sweep S.edge i)
    (n : S.order = W.flatten ++ m) (hs : D.length*q ≤ s) (hd : d ≤ W.length*q)
    (tiny : W.length*q ≤ 2*d) (cost : Costs B r t s d)
    (low : sufficient B r t s d p)
    (T : Finset X) (z : Sparse G B 2 T) (count : T.card ≤ 6*2^j) :
    (experiment I X M q p).prob (fun o =>
      T ⊆ shield G S W.flatten (32*s/p) q (B^r) o.1 o.2.1 o.2.2) ≤ ((1/t)^90)^T.card := by
  have tp : 0 < t := by linarith
  have c' : p ≤ 1 := by linarith
  have s₀ := C.enough g (by decide) room
  have sz (V) (sV : Sparse G B 2 V) : 2 * Levels.count V.card A.δ ≤ vol X :=
    (mul_le_mul_of_nonneg_left (C.count_bound g sV (le_refl A.δ)) (by norm_num)).trans s₀
  have pr := silent_price P A _ sz (C.few g (by decide) (by decide) room) one
    ((mult_bounds A j).2.2.1.trans cap) hv
  apply rate_union (A₀ := 104) (A₁ := 900) (experiment I X M q p) (fun o => silent S o.1 o.2.2)
    (fun o => Alarm.hot G (B^r) q S W.flatten o.2.2 ∪
      fringe G (B^r) (failed G S W.flatten (32*s/p) o.2.1)) f (by intros; omega) T
  · intro V a
    rw [Law.prob,marginal hq hp b c' P un M (fun o => ind (V ⊆ silent S o.1 o.2))]
    have y := pr V (Alarm.sparse_part z a) ((test_capacity A ((card_le_card a).trans count)).trans cap)
    rw [dt] at y
    rw [div_pow,one_pow]
    exact y.trans (pow_le_pow_left₀ (by positivity) (half_le_self (by positivity)) _)
  intro V a
  have nn := S.nodup
  rw [n] at nn
  exact local_union C P M g.base f hq hp b c' e un
    (fun x => (Alarm.hot_price C S P un hq (b.trans c) D W l₀ o
      ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 256)).trans cost.2.2.2.1)
      w tiny x).trans cost.2.2.2.2.2)
    (fun x => flag_risk S hq hp b D W l₀ o w (List.nodup_append.mp nn).1 hs hd x)
    low V (sparse_part z a)


open Slots MeshLift
set_option synthInstance.maxSize 512
variable {n : ℕ}
theorem select_fog (g : RangeOK B (side n) J)
    (A : Profile B) (room : Room A.a J k) (dt : A.a.δ = 1/t^104)
    (f : 2 ≤ t) (fit : B^A.n ≤ side n) (hs : 8*A.s.u ≤ s)
    (hp : 0 < p) (c : p ≤ 1/128) (hd : 0 < d) (ds : 4*d ≤ s)
    (cost : Costs B A.n t s d) (low : sufficient B A.n t s d p)
    (j : ℕ) : ∀ᶠ m in atTop, 0 ≤ chance s m ∧ chance s m ≤ p ∧
    ∃ L : List (Indices 3 n s m), (∃ l, (table n s m).order = L ++ l) ∧
      ∀ ρ : ℝ, capacity A.a j ≤ ρ*V n → ρ ≤ 1 →
        ∀ U, Sparse (tor n) B 2 U → U.card ≤ 6*2^j →
        (lot n s ρ p m).prob (fun o => U ⊆ fog A.n B p L o) ≤ ((1/t)^90)^U.card := by
  let G := tor n
  have sp : 0 < s := by linarith
  have z := (world n).fits g (by decide) (by decide) A room (A.radius ▸ fit)
  filter_upwards [pace_exists (bonds 3 n) G A.s A.a hs,
    (limit_size s).eventually (ge_mem_nhds hp),
    (limit_size s).eventually (ge_mem_nhds hd)] with m hm hq hr
  obtain ⟨pace,time,small⟩ := hm
  change stepSize s m ≤ p at hq
  obtain ⟨qp,qu,sl,su,_⟩ := mesh_bounds G sp m (by linarith)
  let S := table n s m
  let P := gates n s m
  have one : (S.circuit.deck P).OnePoint A.a (Sparse G B 2) :=
    pace.onePoint z (clock_windows 3 n s m (by decide) rfl time) small
  have o : S.order.map S.edge = copies (slots s m) ((sweep (bonds 3 n)).map bond) :=
    const_order _ _ _ bond
  obtain ⟨L,ln,ls,lo⟩ := copies.chunks _ _ o
  have e (i) : S.edge i ∈ G.edges := mem_image.mpr ⟨i.2.1,mem_univ _,rfl⟩
  have ll (l) (hl : l ∈ L) : G.Sweep S.edge l := by
    unfold Ground.Sweep
    rw [ls l hl]
    exact cycle_edges _ _
  rw [← ln] at sl su
  obtain ⟨W,w,⟨m',nm⟩,wl,wu⟩ := partial_sweeps S L ll lo.symm qp (qu.trans hr) (by linarith)
  have b : ∀ i, (P i).mass true = chance s m := equal_rate sp _ _
  refine ⟨qp.le,qu.trans hq, W.flatten, ⟨m',nm⟩, ?_⟩
  intro ρ i l
  have v : ρ*V n ≤ vol (Point 3 n) := by
    rw [vol_eq]; exact mul_le_of_le_one_left (V_pos n).le l
  exact shield_price (world n) P g A.a room f dt i v qp.le hp (qu.trans hq) c
    e b one L W ll lo.symm w nm su wl wu cost low

end Conduct
end Gap

end PD3
