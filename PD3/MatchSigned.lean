module

public import PD3.MatchNearCost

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

def Precision (A : Setup) (s : ℝ) (h k K : ℕ) (j C a δ η ε : ℝ) :=
  0 < A.p ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧ 1 ≤ j ∧ 0 < C ∧
  ε/2^(2*h) ≤ η^10 ∧
  a^4/2 + (allowance j / j^k + (Sync.count (spanAt h+1) * (allowance 2 / 2^K) +
    clockCost s A.p 1 / C)) ≤ δ^8 ∧ a^4/2 ≤ δ^8

def threshold (A : Setup) (h k K : ℕ) :=
  16*(reachBox A (spanAt h+1) K + aperture A k + 1)

def feeBudget (A : Setup) (s β : ℝ) (h k K : ℕ) (C a δ η : ℝ) :=
  6*(δ * expense A s β (spanAt h)) +
    (a * chargeBound A s β h K C + η * flowBound A s β k)

theorem signed_score (r : Accurate A β ρ ε h l) (b : Accurate A β σ ε h L)
    (p : Precision A s h k K j C a δ η ε) (v : threshold A h k K ≤ R)
    (g : 2*H < side n) (f : 2*H < side t)
    (u : (team A ρ σ l L H ok).Agree D R 0 a β α)
    (a₀ : 0 < a) (b₀ : 0 ≤ β) :
    let P := team A ρ σ l L H ok
    ∃ z : Vec, |P.prob.E (fun x => P.tag x * P.smoothValue α h z x)| ≤
      feeBudget A s β h k K C a δ η := by
  intro P
  obtain ⟨hp,d,e,y,m₁,j₀,c,hη,miss,tiny⟩ := p
  obtain ⟨_,_,clear,near,loss,eff⟩ := u
  have w : Unbiased P.prob P.tag P.window := by
    rw [show P.window = _ from team_window A ρ σ l L H ok]
    exact same_windows ρ σ A.p g f
  have pv := price_pos A s b₀
  obtain ⟨z,z₀,z₁⟩ := P.low_subtotal α (R/8) (reachBox A (spanAt h+1) K)
    (d := a * price A s β) (by positivity) eff
  have exc : P.prob.prob (fun x => ¬P.included z h k K C x) ≤ δ^8 :=
    (exclusion r.1 b.1 ok H h k K z c j₀).trans ((add_le_add loss le_rfl).trans miss)
  have t₀ := signed_control clear.2.2.2 w (scarce_smooth r.1 b.1 ok H α h z δ) d e
    (loss.trans tiny) _ exc (P.nearCost_nn α (R/8) h k K hp c z)
  unfold threshold at v
  refine ⟨z,(t₀ (fun x hx => ?_)).trans (add_le_add le_rfl
    (nearCost_mean r b y m₁ hη c z₁ k))⟩
  have w₀ : P.Wide := team_wide r.1.1 b.1.1
  have o : 2*reachBox P.setup (spanAt h+1) K ≤ R/8 := by change 2*reachBox A _ K ≤ _; omega
  have l₀ : R/8/2 + aperture P.setup k ≤ R+3 := by change _ + aperture A k ≤ _; omega
  exact nearCost_bound w₀ clear near z₀ (by omega) o l₀ α (of_not_not hx)

variable {γ : ℝ}

theorem two_rates (r : Represents A β ρ γ h l) (b : Represents A β σ γ h L)
    (p : Precision A s h k K j C a δ η (γ^2)) (v : threshold A h k K ≤ R)
    (g : 2*H < side n) (f : 2*H < side t)
    (u : (team A ρ σ l L H ok).Agree D R 0 a β 0)
    (a₀ : 0 < a) (b₀ : 0 ≤ β) :
    |Pin.mean s ρ n 0 - Pin.mean s σ t 0| ≤
      2 * (γ * (tollFactor A s β + 6) + feeBudget A s β h k K C a δ η) := by
  obtain ⟨z,x⟩ := signed_score r.1 b.1 p v g f u a₀ b₀
  dsimp only [team,pooled] at x
  rw [half_signed,abs_div,abs_of_nonneg (zero_le_two : (0:ℝ) ≤ 2),div_le_iff₀ zero_lt_two] at x
  change |(rooted (lot n s ρ A.p m)).E (smoothed A l 0 h z) -
      (rooted (lot t s σ A.p m)).E (smoothed A L 0 h z)| ≤ _ at x
  rw [abs_le] at x ⊢
  have y := abs_le.mp (r.2 z)
  have w := abs_le.mp (b.2 z)
  constructor <;> linarith

end Panel
end Gap.Sync

end PD3
