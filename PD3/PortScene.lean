module

public import PD3.PortFee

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

open Wind CurrentBand Slots MeshLift
set_option synthInstance.maxSize 512
variable {n m h : ℕ} {s q t ρ M : ℝ}

open Current
variable {d : ℝ}

def obstacles (p : ℝ) (L : List (Indices 3 n s m)) (o : draw n s m) :=
  walls (tor n) (table n s m) L (32*s/p) o.1 o.2.1 o.2.2

theorem select_law (g : RangeOK B (side n) J)
    (A : Profile B) (room : Room A.a J k) (dt : A.a.δ = 1/t^104)
    (f : 2 ≤ t) (fit : B^A.n ≤ side n) (hs : 8*A.s.u ≤ s)
    (hp : 0 < p) (c : p ≤ 1/2) (hd : 0 < d) (ds : 4*d ≤ s)
    (tiny : 16*d ≤ (localRate t ^2)^12)
    (low : Real.exp (-(32*s/p)/2)+8*Real.exp (-(d/p)/2) ≤ (localRate t ^2)^12)
    (j : ℕ) : ∀ᶠ m in atTop, 0 ≤ chance s m ∧ chance s m ≤ p ∧
    ∃ L : List (Indices 3 n s m), (∃ l, (table n s m).order = L ++ l) ∧
      ∀ ρ : ℝ, capacity A.a j ≤ ρ*V n → ρ ≤ 1 →
        ∀ U, Sparse (tor n) B 2 U → U.card ≤ 6*2^j →
        (lot n s ρ p m).prob (fun o => U ⊆ obstacles p L o) ≤ ((1/t)^90)^U.card := by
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
  exact walls_price (world n) P g A.a room f dt i v qp.le hp (qu.trans hq) c
    e b one L W ll lo.symm w nm su wl (by linarith) low

def light (B : ℕ) (p : ℝ) (L : List (Indices 3 n s m)) (o : draw n s m) :=
  covered (world n) B (Gap.level B n) 16 (testLevel n) (obstacles p L o)

def loss (B n : ℕ) := depthCost B 16 (side n) (testLevel n) 1

theorem loss_rapid (B : ℕ) : Rapid (loss B) :=
  Wind.rapid_depth (j := testLevel) B 16 1 (Eventually.of_forall tests_lower)

theorem mesh_price {z : ℝ} (g : RangeOK B (side n) (Gap.level B n))
    (a : testLevel n+6 ≤ Gap.level B n) (hs : 0 < s)
    (l : 0 ≤ chance s m) (hp : 0 < p) (b : chance s m ≤ p) (c : p ≤ 1/2)
    (L : List (Indices 3 n s m)) (v : priceFactor B * (16:ℝ)^3 * z^6 ≤ 1/2)
    (w : ∀ U, Sparse (tor n) B 2 U → U.card ≤ 6*2^testLevel n →
      (lot n s ρ p m).prob (fun o => U ⊆ obstacles p L o) ≤ z^U.card) :
    (lot n s ρ p m).prob (fun o => ¬light B p L o) ≤ loss B n ∧
      ∀ k h : ℕ, ∀ d : Fin 3, (lot n s ρ p m).E (scenePrice B k h d (obstacles p L)) ≤
        bill B k h n s ρ d m := by
  have y : priceFactor B * ((16:ℕ):ℝ)^3 * z^6 ≤ 1/2 := by simpa using v
  refine ⟨covered_risk (world n) _ _ g (by decide) (by omega : testLevel n ≤ Gap.level B n)
    (reach_room g a).1 y w,?_⟩
  intro k h d
  apply scene_bill hs l hp b (by linarith) (obstacles p L)
  rw [← vol_eq]
  exact rare_total (world n) _ _ (by linarith [g.base]) (by decide) y w _


theorem scenes :
    ∀ᶠ s : ℝ in atTop, ∃ (B q : ℕ) (p : ℝ), Ample B ∧ 0 < p ∧ p ≤ 1/2 ∧
      ∀ᶠ n in atTop, RangeOK B (side n) (Gap.level B n) ∧ testLevel n+6 ≤ Gap.level B n ∧
      ∀ᶠ m in atTop, 0 ≤ chance s m ∧ chance s m ≤ p ∧
        ∃ L : List (Indices 3 n s m), (∃ l, (table n s m).order = L ++ l) ∧
        ∀ ρ : ℝ, logSide n^q ≤ ρ*V n → ρ ≤ 1 →
          (lot n s ρ p m).prob (fun o => ¬light B p L o) ≤ loss B n ∧
          ∀ k h : ℕ, ∀ d : Fin 3, (lot n s ρ p m).E (scenePrice B k h d (obstacles p L)) ≤
            bill B k h n s ρ d m := by
  let B := max (max 100000 (81^4*320^2)) (8^111)
  have e : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have a : Ample B := (le_max_right ..).trans (le_max_left ..)
  filter_upwards [Gap.adapt e a (le_max_right ..),eventually_ge_atTop 1] with s h u
  obtain ⟨A,t,δ,hs,dt,cost⟩ := h
  have sp := lt_of_lt_of_le zero_lt_one u
  obtain ⟨p,d,hp,c,hd,ds,tiny,low⟩ := pick_rates sp cost.1
  obtain ⟨q,r⟩ := cap_small A.a
  refine ⟨B,q,p,a,hp,c,?_⟩
  filter_upwards [level_ok e A.a,eventually_ge_atTop (B^A.n),offset_fits e A.a 3,r]
    with n g b j v
  unfold Wind.offset at j
  have i : testLevel n+6 ≤ Gap.level B n := by omega
  refine ⟨g.1,i,?_⟩
  filter_upwards [select_law g.1 A g.2 dt cost.1 (b.trans (Nat.le_add_right n 3)) hs
    hp c hd ds tiny low (testLevel n)] with m y
  obtain ⟨l,z,L,k,w⟩ := y
  refine ⟨l,z,L,k,?_⟩
  intro ρ f t'
  exact mesh_price g.1 i sp l hp z c L (price_small u cost)
    (w ρ ((le_abs_self _).trans (v.2.trans f)) t')


end Conduct
end Gap

end PD3
