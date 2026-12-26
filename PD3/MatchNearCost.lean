module

public import PD3.MatchExclude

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

variable {k : ℕ} {C j a η : ℝ}
def aperture (A : Setup) (k : ℕ) := Canopy.width A.B (A.B^A.r) (k+1) + 16
def nearCost (P : Panel Ω s m) (α : Fin 3) (B h k K : ℕ) (C : ℝ) (z : Vec) (x : Ω) :=
  let M := aperture P.setup k
  (16*C / P.setup.p) * P.subtotal α B (reachBox P.setup (spanAt h+1) K) z x +
  2*(2*(M:ℝ)+2) * (|P.lowFlow α h z x| * Pool.avg P.prob P.window (P.spreads α z M) x)

theorem nearCost_nn (P : Panel Ω s m) (α : Fin 3) (B h k K : ℕ)
    (p : 0 < P.setup.p) (c : 0 < C) (z : Vec) (x : Ω) :
    0 ≤ P.nearCost α B h k K C z x := by
  exact add_nonneg (mul_nonneg (by positivity) (subtotal_nn ..))
    (mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (P.avg_nonneg (fun _ => spreads_nn ..) x)))

theorem nearCost_bound (w : P.Wide) (y : P.ClearFor D R) (g : P.Near R)
    (e : Close (B/2) 0 z) (s₀ : B+1 ≤ R)
    (m₀ : 2*reachBox P.setup (spanAt h+1) K ≤ B)
    (j : B/2+aperture P.setup k ≤ R) (α : Fin 3) (a : P.included z h k K C ω) :
    |P.mix (P.smoothValue α h z) ω| ≤ P.nearCost α B h k K C z ω := by
  have u : P.Ours D R ω := P.focus_source _ _ y a.1
  have p := (sample_thin (w ω) u.2.1.1).positive
  have b : 0 < P.setup.B := lt_of_lt_of_le (by decide) (w ω).1.base
  have d := (reference_info (w ω) u.2.1 z).2
  have z₀ := a.2.1 u.2.1.1
  have f := target_cost w y g a.1 e j (d.trans (Nat.add_le_add_right
    (Canopy.width_mono b _ (Nat.succ_le_succ z₀)) 16)) α
  have t := u.blur w g e s₀ m₀ a.2.2.1 α
  have nn := subtotal_nn P α B (reachBox P.setup (spanAt h+1) K) z ω
  have r := t.trans (mul_le_mul_of_nonneg_right a.2.2.2 (by positivity))
  let S := 2*P.lowFlow α h z ω * P.discrepancy α z ω
  have i := abs_sub_le (P.mix (P.smoothValue α h z) ω) (-S) 0
  rw [sub_zero,sub_zero,abs_neg,sub_neg_eq_add] at i
  dsimp only [nearCost]
  refine i.trans (add_le_add (r.trans_eq (by ring)) ?_)
  unfold S
  rw [abs_mul,abs_mul,abs_of_nonneg zero_le_two]
  exact (mul_le_mul_of_nonneg_left f (by positivity :
    0 ≤ 2*|P.lowFlow α h z ω|)).trans_eq (by ring)

def chargeBound (A : Setup) (s β : ℝ) (h K : ℕ) (C : ℝ) :=
  (16*C/A.p) * (27 * volume (reachBox A (spanAt h+1) K) * price A s β)

def flowBound (A : Setup) (s β : ℝ) (k : ℕ) :=
  let M := aperture A k
  2*(2*(M:ℝ)+2) * volume M * (2*β+2^8*clockCost s A.p 8+3)

theorem nearCost_mean (r : Accurate A β ρ ε h l) (b : Accurate A β σ ε h L)
    {α : Fin 3} (d : 0 < η) (f : η ≤ 1) (g : ε/2^(2*h) ≤ η^10) (c : 0 < C)
    (x : (team A ρ σ l L H ok).prob.E
      ((team A ρ σ l L H ok).subtotal α B (reachBox A (spanAt h+1) K) z) ≤
      27 * volume (reachBox A (spanAt h+1) K) * (a * price A s β)) (k : ℕ) :
    let P := team A ρ σ l L H ok
    P.prob.E (P.nearCost α B h k K C z) ≤
      a * chargeBound A s β h K C + η * flowBound A s β k := by
  intro P
  have hp := r.1.1.2.2.2.2.2.2.2.2.1
  let M := aperture A k
  unfold nearCost
  rw [Law.add,Law.const_mul,Law.const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ 16*C/A.p))
    (mul_le_mul_of_nonneg_left (lowFlow_spreads r b ok H α z M d f g)
      (by positivity : 0 ≤ 2*(2*(M:ℝ)+2)))).trans_eq ?_
  dsimp only [M,chargeBound,flowBound]
  ring

end Panel
end Gap.Sync

end PD3
