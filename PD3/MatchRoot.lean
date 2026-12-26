module

public import PD3.MatchFade
public import PD3.MatchTravel

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool CurrentBand Wind
variable {q e M U : ℕ} {ε : ℝ}

variable {R d : ℕ} {u : ℝ}

def Local (R : ℕ) (x : Root n s m) :=
  let S := table n s m
  Stays S (tor n) S.order R x.1.2.2 x.2 ∧ Stays S (tor n) S.order.reverse R x.1.2.2 x.2

theorem mesh_stays (hs : 0 < s) (hu : 0 < u) (h : s ≤ u) (hr : 512*u ≤ R)
    (hq : stepSize s m ≤ 1/128) (x : Point 3 n) :
    (joint (gates n s m)).prob (fun w =>
      ¬(Stays (table n s m) (tor n) (table n s m).order R w x ∧
        Stays (table n s m) (tor n) (table n s m).order.reverse R w x)) ≤ 2/u := by
  obtain ⟨a,b,_,y,_⟩ := mesh_bounds (tor n) hs m (by linarith)
  have g (l : List (Indices 3 n s m)) (hl : l ∈ rows n s m) :
      (tor n).Sweep (table n s m).edge l := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    rw [Ground.Sweep,row,List.map_map]
    exact cycle_edges _ _
  refine stays_both _ _ (equal_rate hs _ _) a.le (b.trans hq) (rows n s m) g
    (rows_order _ _ _).symm x hu hr ?_
  rw [rows,List.length_map,ticks_length]
  linarith

theorem rooted_mean (μ : Law (draw n s m)) (f : Root n s m → Prop)
    (h : ∀ x, μ.prob (fun o => f (o,x)) ≤ u) :
    (rooted μ).prob f ≤ u := by
  rw [rooted,Law.prob,Law.pair_E,Law.swap]
  exact (Law.mono _ h).trans_eq (Law.const ..)

theorem local_bound (n : ℕ) (hs : 0 < s) (hu : 0 < u) (h : s ≤ u) (hr : 512*u ≤ R)
    (hp : 0 < p) (z : p ≤ 1) (ρ : ℝ) :
    ∀ᶠ m in atTop, (rooted (lot n s ρ p m)).prob (fun x => ¬Local R x) ≤ 2/u := by
  filter_upwards [(limit_size s).eventually (ge_mem_nhds hp),
    (limit_size s).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/128))] with m g j
  obtain ⟨a,b,_⟩ := mesh_bounds (tor n) hs m (le_trans g z)
  apply rooted_mean
  intro x
  let S := table n s m
  let F (o : SampleSpace (Indices 3 n s m) (Point 3 n)) :=
    ind (¬(Stays S (tor n) S.order R o.2 x ∧ Stays S (tor n) S.order.reverse R o.2 x))
  change (lot n s ρ p m).E (fun o => F (o.1,o.2.2)) ≤ _
  rw [Conduct.marginal a.le hp (b.trans g) z (gates n s m) (equal_rate hs _ _) _ F,
    rateLaw,Law.pair_E]
  simp only [F,Law.const]
  exact mesh_stays hs hu h hr j x

def advance (k : ℕ) (x : Root n s m) := (x.1, (cycleOf x.1)^[k] x.2)

def LoopLocal (M R : ℕ) (x : Root n s m) := ∀ k < M, Local R (advance k x)

theorem cycle_fixed (μ : Law (draw n s m)) (k : ℕ) :
    Preserves (rooted μ) (advance k) := by
  intro f
  rw [rooted,Law.pair_E,Law.pair_E]
  refine Law.congr _ fun o => ?_
  rw [uniform_E,uniform_E]
  exact congrArg (· / vol _) (Equiv.sum_comp
    (Equiv.ofBijective _ ((cycleOf o).bijective.iterate k)) (fun x => f (o,x)))

theorem loops_bound (μ : Law (draw n s m)) (M : ℕ)
    (h : (rooted μ).prob (fun x => ¬Local R x) ≤ u) :
    (rooted μ).prob (fun x => ¬LoopLocal M R x) ≤ M * u := by
  let F (i : ℕ) (x : Root n s m) := ¬Local R (advance i x)
  refine ((rooted μ).prob_le_sum (range M) F ?_).trans ?_
  · intro x y
    unfold LoopLocal at y
    push Not at y
    simpa [F] using y
  have t (i) : (rooted μ).prob (F i) ≤ u :=
    (cycle_fixed μ i (fun x => ind (¬Local R x))).le.trans h
  exact (sum_le_card_nsmul _ _ u (fun i _ => t i)).trans_eq (by rw [card_range,nsmul_eq_mul])

def Neighbors (d : ℕ) (F : Root n s m → Prop) (x : Root n s m) :=
  ∀ z, Close d 0 z → F (moveRoot z x)

def count (d : ℕ) : ℝ := ((2*d+1:ℕ):ℝ)^3

theorem count_pos (d : ℕ) : 0 < count d := by unfold count; positivity

theorem neighbors_bound (μ : Law (draw n s m)) (d : ℕ) (F : Root n s m → Prop)
    (h : (rooted μ).prob (fun x => ¬F x) ≤ u) :
    (rooted μ).prob (fun x => ¬Neighbors d F x) ≤ count d * u := by
  let f (i : Vec) (x : Root n s m) := ¬F (moveRoot i x)
  refine ((rooted μ).prob_le_sum (cube (0 : Vec) d) f ?_).trans ?_
  · intro x y
    unfold Neighbors at y
    push Not at y
    simpa [f] using y
  have t (i) : (rooted μ).prob (f i) ≤ u :=
    ((root_fixed μ).1 i (fun x => ind (¬F x))).le.trans h
  exact (sum_le_card_nsmul _ _ u (fun i _ => t i)).trans_eq (by
    rw [cube_card,nsmul_eq_mul,Nat.cast_pow]; rfl)

theorem and_bound {Ω : Type} [Fintype Ω] (P : Law Ω) {F G : Ω → Prop} {v : ℝ}
    (h : P.prob (fun x => ¬F x) ≤ u) (t : P.prob (fun x => ¬G x) ≤ v) :
    P.prob (fun x => ¬(F x ∧ G x)) ≤ u+v := by
  simp only [not_and_or]
  exact (Alarm.or_le _ _ _).trans (add_le_add h t)

end Gap.Sync

end PD3
