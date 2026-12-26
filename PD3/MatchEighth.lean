module

public import PD3.MatchLowFlow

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

variable {ι : Type} [Fintype ι]

theorem commute_E (μ : Law Ω) (ν : Law ι) (f : Ω → ι → ℝ) :
    μ.E (fun x => ν.E (f x)) = ν.E (fun y => μ.E fun x => f x y) := by
  unfold Law.E
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

omit [Fintype Ω] in
theorem eighth {g : (Ω → ℝ) → ℝ}
    (h : ∀ f, g f ^ 2 ≤ g (fun x => (f x) ^ 2)) (f : Ω → ℝ) :
    g f ^ 8 ≤ g (fun x => (f x) ^ 8) := by
  have u := h (fun x => f x ^ 2)
  have v := h (fun x => (f x ^ 2) ^ 2)
  have t := pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀
    (sq_nonneg _) (h f) 2).trans u) 2
  simpa only [← pow_mul] using t.trans v

theorem lowFlow_eighth (a : Funded A β ρ l) (b : Funded A β σ L)
    (ok : Both n t s m → Prop) (H : ℕ) (α : Fin 3) (h : ℕ) (z : Vec) :
    let P := team A ρ σ l L H ok
    P.prob.E (fun x => P.lowFlow α h z x ^ 8) ≤ 2^8 * clockCost s A.p 8 := by
  intro P
  let F x i := P.fluxAt α (shiftBy z (h := h) i) x
  refine le_trans (b := P.prob.E fun x => (lens h).E fun i => F x i ^ 8)
    (P.prob.mono fun x => eighth (g := (lens h).E) (exp_square _) (F x)) ?_
  rw [commute_E]
  refine le_trans ((lens h).mono fun i => ?_) ((lens h).const _).le
  let v := shiftBy z i
  have t : P.Wide := team_wide a.1 b.1
  refine le_trans (b := P.prob.E fun x => 2^8 * loadAt (P.src x).2.2 v ^ 8)
    (P.prob.mono fun x => ?_) ?_
  · rw [← mul_pow,← show |F x i|^8 = F x i ^ 8 from Even.pow_abs (⟨4,rfl⟩ : Even 8) _]
    exact pow_le_pow_left₀ (abs_nonneg _) (liveFlow_bound (t x) α (moveRoot v (P.src x).2.2)) _
  rw [Law.const_mul]
  exact mul_le_mul_of_nonneg_left (team_load a b ok H v 8) (by positivity)

theorem avg_transfer (μ : Law Ω) {ι : Type} (F : Ω → ι) (f g : Ω → ℝ) :
    μ.E (fun x => f x * avg μ F g x) = μ.E (fun x => avg μ F f x * g x) := by
  rw [← Pool.pull μ (avg_local μ F f) g]
  refine Eq.trans ?_ (μ.congr (fun x => mul_comm _ _))
  rw [Pool.pull μ (avg_local μ F g) f]
  exact μ.congr fun x => mul_comm _ _

theorem avg_eighth (μ : Law Ω) {ι : Type} (F : Ω → ι) (f : Ω → ℝ) :
    μ.E (fun x => (avg μ F f x)^8) ≤ μ.E (fun x => (f x)^8) := by
  rw [← avg_total μ F (fun x => (f x)^8)]
  refine μ.mono_on fun x d => ?_
  exact eighth (g := fun g => avg μ F g x) (fun g => avg_square μ F g d) f

theorem lowFlow_spreads (a : Accurate A β ρ ε h l) (b : Accurate A β σ ε h L)
    (ok : Both n t s m → Prop) (H : ℕ) (α : Fin 3) (z : Vec) (M : ℕ)
    (d : 0 < δ) (f : δ ≤ 1) (g : ε/2^(2*h) ≤ δ^10) :
    let P := team A ρ σ l L H ok
    P.prob.E (fun x => |P.lowFlow α h z x| * Pool.avg P.prob P.window (P.spreads α z M) x) ≤
      δ * volume M * (2*β+2^8*clockCost s A.p 8+3) := by
  intro P
  let v x := |P.lowFlow α h z x|
  rw [avg_transfer]
  refine faint_factor a.1 b.1 ok H α z M d f ?_ ?_
  · refine le_trans (b := P.prob.E (Pool.avg P.prob P.window (fun x => v x ^ 2)))
      (P.prob.mono_on fun x j => avg_square _ _ _ j) ?_
    rw [avg_total]
    simp only [v,sq_abs]
    exact (lowFlow_square a b ok H α z).trans g
  refine (avg_eighth P.prob P.window v).trans ?_
  simp only [v,Even.pow_abs (⟨4,rfl⟩ : Even 8)]
  exact lowFlow_eighth a.1 b.1 ok H α h z

end Panel
end Gap.Sync

end PD3
