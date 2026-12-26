module

public import PD3.MatchWeights

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

open Wind CurrentBand
variable {h : ℕ} {β σ δ ε : ℝ} {ok : Both n t s m → Prop}

def smoothValue (P : Panel Ω s m) (α : Fin 3) (h : ℕ) (z : Vec) (x : Ω) :=
  smoothed P.setup (P.src x).2.1 α h z (P.src x).2.2

def loadMean (P : Panel Ω s m) (h : ℕ) (z : Vec) (x : Ω) :=
  (lens h).E fun i => loadAt (P.src x).2.2 (shiftBy z i)

theorem scarce_smooth (a : Funded A β ρ l) (b : Funded A β σ L)
    (ok : Both n t s m → Prop) (H : ℕ) (α : Fin 3) (h : ℕ) (z : Vec) (δ : ℝ) :
    let P := team A ρ σ l L H ok
    SmallOn P.prob δ (δ * expense A s β (spanAt h)) (P.smoothValue α h z) := by
  intro P w e
  let f x i := P.anchoredFee α z (shiftBy z (h := h) i) x
  refine le_trans (b := P.prob.E fun x => (lens h).E fun i => w x * |f x i|)
    (P.prob.mono fun x => ?_) ?_
  · rw [Law.const_mul]
    exact mul_le_mul_of_nonneg_left (exp_abs _ (f x)) (e.2.2.1 x)
  rw [commute_E]
  exact ((lens h).mono fun i => scarce_fee a b ok H α (shiftBy_close z i) e).trans_eq
    ((lens h).const _)

theorem mean_load (a : Funded A β ρ l) (b : Funded A β σ L)
    (ok : Both n t s m → Prop) (H h : ℕ) (z : Vec) :
    let P := team A ρ σ l L H ok
    P.prob.E (P.loadMean h z) ≤ clockCost s A.p 1 := by
  intro P
  unfold loadMean
  rw [commute_E]
  refine le_trans ((lens h).mono fun i => ?_) ((lens h).const _).le
  simpa only [pow_one] using team_load a b ok H (shiftBy z i) 1

theorem loadMean_nn (P : Panel Ω s m) (h : ℕ) (z : Vec) (x : Ω) :
    0 ≤ P.loadMean h z x :=
  (lens h).nonneg_E fun _ => zero_le_one.trans (one_weight ..)

theorem mix_lens (P : Panel Ω s m) (α : Fin 3) (h : ℕ) (z : Vec) (ω : Ω) :
    P.mix (P.smoothValue α h z) ω =
      (lens h).E fun i => P.mix (P.anchoredFee α z (shiftBy z i)) ω := by
  change P.mix (fun y => (lens h).E fun i => P.anchoredFee α z (shiftBy z i) y) ω = _
  simp only [Law.E,mix_sum,mix_times]

theorem Ours.blur (u : P.Ours D R ω) (a : P.Wide) (q : P.Near R)
    (e : Close (B/2) 0 z) (s₀ : B+1 ≤ R)
    (m₀ : 2*reachBox P.setup (spanAt h+1) K ≤ B)
    (j : Neighbors (spanAt h+1) (short P.setup (P.src ω).2.1 K)
      (moveRoot z (P.src ω).2.2)) (α : Fin 3) :
    |P.mix (P.smoothValue α h z) ω + 2 * P.lowFlow α h z ω * P.discrepancy α z ω| ≤
      P.loadMean h z ω * (16*(P.subtotal α B (reachBox P.setup (spanAt h+1) K) z ω /
        P.setup.p)) := by
  rw [mix_lens,lowFlow,smoothedFlow,← Law.const_mul,← Law.mul_const,← Law.add,
    loadMean,← Law.mul_const]
  exact (exp_abs _ _).trans ((lens h).mono fun i =>
    u.near_bound a q e s₀ m₀ j α (shiftBy_close z i))

theorem load_excess (a : Funded A β ρ l) (b : Funded A β σ L)
    (ok : Both n t s m → Prop) (H h : ℕ) (z : Vec) {C : ℝ} (d : 0 < C) :
    let P := team A ρ σ l L H ok
    P.prob.prob (fun x => ¬P.loadMean h z x ≤ C) ≤ clockCost s A.p 1 / C := by
  intro P
  rw [Law.prob, le_div_iff₀ d,← Law.mul_const]
  refine (P.prob.mono fun x => ?_).trans (mean_load a b ok H h z)
  by_cases y : P.loadMean h z x ≤ C
  · rw [ind_false (not_not.mpr y),zero_mul]
    exact loadMean_nn ..
  rw [ind_true y,one_mul]
  exact le_of_not_ge y

end Panel
end Gap.Sync

end PD3
