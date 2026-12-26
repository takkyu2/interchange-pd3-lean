module

public import PD3.BlendSmooth
public import PD3.BlendOwed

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
set_option synthInstance.maxSize 1024
def blendSmooth (P : Panel Ω s m) (c : Bool) (ι α : Fin 3) (h : ℕ) (z : Vec) (x : Ω) :=
  blendAt P.setup (P.src x).2.1 c ι α h z (P.src x).2.2

theorem scarce_blendSmooth (a : Funded A β ρ l) (b : Funded A β σ L)
    (ok : Both n t s m → Prop) (H : ℕ) (c : Bool) (ι α : Fin 3) (h : ℕ) (z : Vec) (δ : ℝ) :
    let P := team A ρ σ l L H ok
    SmallOn P.prob δ (δ * expense A s β (spanAt h)) (P.blendSmooth c ι α h z) := by
  intro P w e
  let f x i := P.blendFee c ι α z (shiftBy z (h := h) i) x
  refine le_trans (b := P.prob.E fun x => (lens h).E fun i => w x * |f x i|)
    (P.prob.mono fun x => ?_) ?_
  · rw [Law.const_mul]
    exact mul_le_mul_of_nonneg_left (exp_abs _ (f x)) (e.2.2.1 x)
  rw [commute_E]
  exact ((lens h).mono fun i => scarce_blend a b ok H c ι α (shiftBy_close z i) e).trans_eq
    ((lens h).const _)

theorem mix_blend (P : Panel Ω s m) (c : Bool) (ι α : Fin 3) (h : ℕ) (z : Vec) (ω : Ω) :
    P.mix (P.blendSmooth c ι α h z) ω =
      (lens h).E fun i => P.mix (P.blendFee c ι α z (shiftBy z i)) ω := by
  change P.mix (fun y => (lens h).E fun i => P.blendFee c ι α z (shiftBy z i) y) ω = _
  simp only [Law.E,mix_sum,mix_times]

theorem Ours.dual_blur (u : P.Ours D R ω) (a : P.Wide) (q : P.Near R)
    (e : Close (B/2) 0 z) (s₀ : B+1 ≤ R)
    (m₀ : 2*reachBox P.setup (spanAt h+1) K ≤ B)
    (j : Neighbors (spanAt h+1) (short P.setup (P.src ω).2.1 K)
      (moveRoot z (P.src ω).2.2)) (ι α : Fin 3) :
    |P.mix (P.blendSmooth true ι α h z) ω + 2 * P.lowFlow ι h z ω * P.discrepancy α z ω| ≤
      P.loadMean h z ω * (16*(P.subtotal α B (reachBox P.setup (spanAt h+1) K) z ω /
        P.setup.p)) := by
  rw [mix_blend,lowFlow,smoothedFlow,← Law.const_mul,← Law.mul_const,← Law.add,
    loadMean,← Law.mul_const]
  exact (exp_abs _ _).trans ((lens h).mono fun i =>
    u.dual_near_bound a q e s₀ m₀ j ι α (shiftBy_close z i))

theorem Ours.blank_blur (u : P.Ours D R ω) (a : P.Wide)
    (e : Close (B/2) 0 z) (s₀ : B+1 ≤ R)
    (m₀ : 2*reachBox P.setup (spanAt h+1) K ≤ B) (ι α : Fin 3) :
    P.mix (P.blendSmooth false ι α h z) ω = 0 := by
  rw [mix_blend]
  refine Eq.trans ?_ ((lens h).const 0)
  refine Law.congr _ fun i => Uses.blank_site_mix u a (fun j r => ?_) ι α z
  have t : Close (spanAt h+1) z ((byButton (shiftBy z i) j).pos r) :=
    (shiftBy_close z i).tri ((byButton _ j).between false r)
  exact e.extend t (by unfold reachBox at m₀; omega)

theorem dual_spreads (a : Accurate A β ρ ε h l) (b : Accurate A β σ ε h L)
    (ok : Both n t s m → Prop) (H : ℕ) (ι α : Fin 3) (z : Vec) (M : ℕ)
    (d : 0 < δ) (f : δ ≤ 1) (g : ε/2^(2*h) ≤ δ^10) :
    let P := team A ρ σ l L H ok
    P.prob.E (fun x => |P.lowFlow ι h z x| * Pool.avg P.prob P.window (P.spreads α z M) x) ≤
      δ * volume M * (2*β+2^8*clockCost s A.p 8+3) := by
  intro P
  let v x := |P.lowFlow ι h z x|
  rw [avg_transfer]
  refine faint_factor a.1 b.1 ok H α z M d f ?_ ?_
  · refine le_trans (b := P.prob.E (Pool.avg P.prob P.window (fun x => v x ^ 2)))
      (P.prob.mono_on fun x j => avg_square _ _ _ j) ?_
    rw [avg_total]
    simp only [v,sq_abs]
    exact (lowFlow_square a b ok H ι z).trans g
  refine (avg_eighth P.prob P.window v).trans ?_
  simp only [v,Even.pow_abs (⟨4,rfl⟩ : Even 8)]
  exact lowFlow_eighth a.1 b.1 ok H ι h z

end Panel
end Gap.Sync

end PD3
