module

public import PD3.TagControl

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
variable {δ β σ τ a : ℝ} {ok : Both n t s m → Prop} {tag : Both n t s m → ℝ}

variable {h k : ℕ} {ε C j η : ℝ}

theorem tilt_near (r : Accurate A β ρ ε h l) (b : Accurate A β σ ε h L)
    {α : Fin 3} (d : 0 < η) (f : η ≤ 1) (g : ε/2^(2*h) ≤ η^10) (c : 0 < C)
    (x : (tilt tag A ρ σ l L H ok).prob.E
      ((tilt tag A ρ σ l L H ok).subtotal α B (reachBox A (spanAt h+1) K) z) ≤
      27 * volume (reachBox A (spanAt h+1) K) * (a * price A s β)) (k : ℕ) :
    let P := tilt tag A ρ σ l L H ok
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

theorem tilt_score (r : Accurate A β ρ ε h l) (b : Accurate A β σ ε h L)
    (p : Precision A s h k K j C a δ η ε) (v : threshold A h k K ≤ R)
    (w : norm₁ (pooled n t s ρ σ A.p m) (avg (pooled n t s ρ σ A.p m)
      (view walk rawAt H) tag) ≤ a^4)
    (u : (tilt tag A ρ σ l L H ok).Agree D R 0 a β α)
    (a₀ : 0 < a) (b₀ : 0 ≤ β) :
    let P := tilt tag A ρ σ l L H ok
    ∃ z : Vec, |P.prob.E (fun x => P.tag x * P.smoothValue α h z x)| ≤
      2*feeBudget A s β h k K C a δ η := by
  intro P
  obtain ⟨hp,d,e,y,m₁,j₀,c,hη,miss,tiny⟩ := p
  obtain ⟨_,_,clear,near,loss,eff⟩ := u
  have z₃ : norm₁ P.prob (avg P.prob P.window P.tag) ≤ 2*δ^8 := by
    change norm₁ (pooled n t s ρ σ A.p m) (avg (pooled n t s ρ σ A.p m)
      (team A ρ σ l L H ok).window tag) ≤ _
    rw [team_window]
    exact w.trans (by linarith only [tiny])
  have pv := price_pos A s b₀
  obtain ⟨z,z₀,z₁⟩ := P.low_subtotal α (R/8) (reachBox A (spanAt h+1) K)
    (d := a * price A s β) (by positivity) eff
  have exc : P.prob.prob (fun x => ¬P.included z h k K C x) ≤ δ^8 :=
    (exclusion r.1 b.1 ok H h k K z c j₀).trans ((add_le_add loss le_rfl).trans miss)
  have t₀ := tag_control clear.2.2.2 z₃ (scarce_smooth r.1 b.1 ok H α h z δ) d e
    (loss.trans tiny) _ exc (P.nearCost_nn α (R/8) h k K hp c z)
  unfold threshold at v
  have w₁ := tilt_near (tag := tag) (α := α) (B := R/8) (K := K) (z := z)
    (ok := ok) (H := H) r b y m₁ hη c z₁ k
  have f₁ : 0 ≤ P.prob.E (P.nearCost α (R/8) h k K C z) :=
    P.prob.nonneg_E (P.nearCost_nn α (R/8) h k K hp c z)
  have f₂ := (scarce_smooth r.1 b.1 ok H α h z δ)
  have f₃ : 0 ≤ δ * expense A s β (spanAt h) := by
    have q := f₂ (fun _ => 0) ⟨d,e,fun _ => le_rfl,fun _ => zero_le_one,by rw [Law.const];positivity⟩
    simpa only [zero_mul,Law.const] using q
  refine ⟨z,(t₀ (fun x hx => ?_)).trans ?_⟩
  swap
  · dsimp only at w₁
    unfold feeBudget
    linarith only [w₁,f₁,f₃]
  have w₀ : P.Wide := team_wide (ok := ok) (ρ := ρ) (σ := σ) (H := H) (A := A) r.1.1 b.1.1
  have o : 2*reachBox P.setup (spanAt h+1) K ≤ R/8 := by change 2*reachBox A _ K ≤ _; omega
  have l₀ : R/8/2 + aperture P.setup k ≤ R+3 := by change _ + aperture A k ≤ _; omega
  exact nearCost_bound w₀ clear near z₀ (by omega) o l₀ α (of_not_not hx)
end Panel
end Gap.Sync

end PD3
