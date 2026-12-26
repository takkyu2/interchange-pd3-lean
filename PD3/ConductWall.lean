module

public import PD3.ConductFlags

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

open Current Probe
variable {p K ε : ℝ} {h w : I → Bool} {l m : List I} {S : Schedule I X} {a : I → ℝ}
  {U : Finset X} {τ : Equiv.Perm X} {u : X → X → ℝ}
open Wind
variable {q s d M t : ℝ} (P : I → Law Bool)
abbrev Scene (I X : Type) := Finset X × ((I → Bool) × (I → Bool))

theorem silent_test {T : Finset X} {o : SampleSpace I X}
    (d : T ⊆ silent S o.1 o.2) : markedTest S T T o := by
  let R := face S.circuit.first o.1
  let U := face S.circuit.first T
  let π := S.circuit.perm o.2
  intro z h
  have y : z ∈ dead π R := by
    obtain ⟨u,b,rfl⟩ := mem_image.mp h
    exact (in_slice ..).mp (d b)
  have g := pin_live π (mem_union_left R h)
  have e : Current.tip π (U ∪ R) z ∈ dead π R :=
    (dead_iterate π R z (lag π (U ∪ R) z + 1)).mpr y
  have w : Current.tip π (U ∪ R) z ∉ R :=
    fun k => disjoint_left.mp (dead_disjoint _ _) k e
  change Route.exit π (U ∪ R) z ∈ (U \ R).image some
  rw [exit_tip g]
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨(mem_union.mp (tip_pin g)).resolve_right w,w⟩)

variable [Nonempty X]

theorem silent_price (a : Levels) (sp : Finset X → Prop)
    (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : (S.circuit.deck P).OnePoint a sp)
    (hn : a.N₀ ≤ M) (hv : M ≤ vol X)
    (T : Finset X) (ht : sp T) (hk : Levels.count T.card a.δ ≤ M) :
    (rateLaw X P M).prob (fun o => T ⊆ silent S o.1 o.2) ≤ (a.δ/2)^T.card := by
  by_cases b : T.card = 0
  · rw [b,pow_zero]; exact (Law.prob_mem ..).2
  refine ((rateLaw X P M).prob_mono
    (fun o h => silent_test (S := S) (T := T) (o := o) h)).trans ?_
  rw [marked_price]
  refine ((S.circuit.deck P).sparse_subtest a sp size few one hn hv T ht hk T subset_rfl).trans_eq ?_
  rw [mul_div_cancel_right₀ _ (by exact_mod_cast b : (T.card:ℝ) ≠ 0)]

def localRate (t : ℝ) := (1/t)^1000 / 2

include C in
omit [Nonempty X] in
theorem prefix_wall (M : ℝ) (hq : 0 ≤ q) (hp : 0 < p) (b : q ≤ p) (c : p ≤ 1)
    (e : ∀ i, S.edge i ∈ G.edges) (u : ∀ i, (P i).mass true = q) (g : 2 ≤ B) (f : 2 ≤ t)
    (y : ∀ x, (joint P).prob (fun w => x ∈ fired S l w) ≤ (localRate t ^2)^12)
    (z : ∀ x, (Flags.marks I q p).prob (fun h => x ∈ failed G S l K h) ≤ (localRate t ^2)^12)
    (T : Finset X) (h : Sparse G B 2 T) :
    (experiment I X M q p).prob (fun o =>
      T ⊆ fired S l o.2.2 ∪ failed G S l K o.2.1) ≤ ((1/t)^1000)^T.card := by
  have tp : 0 < t := by linarith
  have a : 0 ≤ localRate t := by unfold localRate; positivity
  have w : localRate t ≤ 1 := by
    unfold localRate
    linarith only [pow_le_one₀ (by positivity : 0 ≤ 1/t)
      ((div_le_one tp).mpr (by linarith)) (n := 1000)]
  rw [show (1/t)^1000 = 2 * localRate t by unfold localRate; ring]
  refine union_sparse _ (fun o : Scene I X => fired S l o.2.2)
    (fun o => failed G S l K o.2.1) a w ?_ ?_ T h
  · intro U s
    rw [Law.prob,marginal hq hp b c P u M (fun o => ind (U ⊆ fired S l o.2)),rateLaw,Law.pair_E]
    simp only [Law.const]
    exact sparse_local C e P fired_local (sq_nonneg _) (pow_le_one₀ a w) g y s
  intro U s
  simp only [Law.prob,experiment,Law.pair_E,flags_E,Law.const]
  exact sparse_local C e (fun _ => Law.coin (q/p)) failed_local (sq_nonneg _)
    (pow_le_one₀ a w) g z s

include C in
theorem walls_price (g : RangeOK B N J) (A : Levels) (room : Room A J k) (f : 2 ≤ t)
    (dt : A.δ = 1/t^104) (cap : capacity A j ≤ M) (hv : M ≤ vol X)
    (hq : 0 ≤ q) (hp : 0 < p) (b : q ≤ p) (c : p ≤ 1/2)
    (e : ∀ i, S.edge i ∈ G.edges) (un : ∀ i, (P i).mass true = q)
    (one : (S.circuit.deck P).OnePoint A (Sparse G B 2))
    (D W : List (List I)) (l₀ : ∀ i ∈ D, G.Sweep S.edge i)
    (o : S.order = D.flatten) (w : ∀ i ∈ W, G.Sweep S.edge i)
    (n : S.order = W.flatten ++ m) (hs : D.length*q ≤ s) (hd : d ≤ W.length*q)
    (tiny : 8*(W.length*q) ≤ (localRate t ^2)^12)
    (low : Real.exp (-(32*s/p)/2)+8*Real.exp (-(d/p)/2) ≤ (localRate t ^2)^12)
    (T : Finset X) (z : Sparse G B 2 T) (r : T.card ≤ 6*2^j) :
    (experiment I X M q p).prob (fun o =>
      T ⊆ walls G S W.flatten (32*s/p) o.1 o.2.1 o.2.2) ≤ ((1/t)^90)^T.card := by
  have tp : 0 < t := by linarith
  have c' : p ≤ 1 := by linarith
  have s₀ := C.enough g (by decide) room
  have sz (V) (sV : Sparse G B 2 V) : 2 * Levels.count V.card A.δ ≤ vol X :=
    (mul_le_mul_of_nonneg_left (C.count_bound g sV (le_refl A.δ)) (by norm_num)).trans s₀
  have pr := silent_price P A _ sz (C.few g (by decide) (by decide) room) one
    ((mult_bounds A j).2.2.1.trans cap) hv
  apply merge_price (experiment I X M q p) (fun o => silent S o.1 o.2.2)
    (fun o => fired S W.flatten o.2.2 ∪ failed G S W.flatten (32*s/p) o.2.1) f T
  · intro V a
    rw [Law.prob,marginal hq hp b c' P un M (fun o => ind (V ⊆ silent S o.1 o.2))]
    have y := pr V (Alarm.sparse_part z a) ((test_capacity A ((card_le_card a).trans r)).trans cap)
    rw [dt] at y
    exact y.trans (pow_le_pow_left₀ (by positivity) (half_le_self (by positivity)) _)
  intro V a
  have nn := S.nodup
  rw [n] at nn
  exact prefix_wall C P M hq hp b c' e un (show 2 ≤ B by linarith [g.base]) f
    (fun x => (fire_risk P un hq W w x).trans tiny)
    (fun x => (flag_risk S hq hp b D W l₀ o w (List.nodup_append.mp nn).1 hs hd x).trans low)
    V (Alarm.sparse_part z a)

end Conduct
end Gap

end PD3
