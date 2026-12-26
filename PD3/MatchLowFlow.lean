module

public import PD3.MatchBand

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

def Accurate (A : Setup) (β ρ ε : ℝ) (h : ℕ) (l : List (Indices 3 n s m)) :=
  Funded A β ρ l ∧ h ≤ lastLevel n ∧
    ∀ α, bill A.B A.k h n s ρ α m ≤ ε * V n

theorem Accurate.room (a : Accurate A β ρ ε h l) : spanAt h < side n := by
  have u := a.1.1.2.2.2.2.2.1.1
  have w : 2^h ≤ (2:ℕ)^lastLevel n := Nat.pow_le_pow_right (by decide) a.2.1
  unfold spanAt
  have : 0 < (2:ℕ)^h := by positivity
  omega

theorem Accurate.price (a : Accurate A β ρ ε h l) (α : Fin 3) :
    (lot n s ρ A.p m).E (scenePrice A.B A.k h α (Conduct.obstacles A.p l)) ≤ ε * V n :=
  (a.1.2.2.2.2.2.2.1 h α).trans (a.2.2 α)

theorem Accurate.smoothed_low (a : Accurate A β ρ ε h l) (α : Fin 3) (z : Vec) :
    (rooted (lot n s ρ A.p m)).E (fun x => (smoothedFlow A l α h z x)^2) ≤
      ε / 2^(2*h) := by
  rw [root_mean,le_div_iff₀' (by positivity),← mul_div_assoc,div_le_iff₀ (V_pos n),
    ← Law.const_mul]
  refine le_trans (Law.mono _ fun o => ?_) (a.price α)
  let F y := liveFlow A l α (o,y)
  have d : (∑ x, smoothedFlow A l α h z (o,x) ^ 2) = ∑ x, (double h F x)^2 := by
    simp only [center_flow A l α a.room]
    exact at_sum z (fun y => (double h F y)^2)
  rw [d]
  refine (double_band a.room F).trans ?_
  by_cases v : Pool.usable A l o
  · have e : F = sceneFlow α o := by ext; simp [F,liveFlow,v]
    rw [e]
    exact price_band (lt_of_lt_of_le (by decide) a.1.1.1.base) a.2.1 _ _ _
  have e : F = 0 := by ext; simp [F,liveFlow,v]
  rw [e]
  simp only [Tent.band,Pi.zero_apply,zero_mul,sum_const_zero,zero_pow (by decide : 2 ≠ 0)]
  exact test_price_nn ..

def lowFlow (P : Panel Ω s m) (α : Fin 3) (h : ℕ) (z : Vec) (y : Ω) :=
  smoothedFlow P.setup (P.src y).2.1 α h z (P.src y).2.2

theorem lowFlow_square (a : Accurate A β ρ ε h l) (b : Accurate A β σ ε h L)
    (ok : Both n t s m → Prop) (H : ℕ) (α : Fin 3) (z : Vec) :
    let P := team A ρ σ l L H ok
    P.prob.E (fun x => P.lowFlow α h z x ^ 2) ≤ ε / 2^(2*h) := by
  dsimp only [lowFlow,team,pooled]
  rw [half_E,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add (a.smoothed_low α z) (b.smoothed_low α z)).trans_eq (by ring)

end Panel
end Gap.Sync

end PD3
