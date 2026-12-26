module

public import PD3.TagIncome
public import PD3.TagScore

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

open Canopy

open Marks
variable {q e : ℕ}

variable {Q N r : ℕ} {τ γ : ℝ} {T : ℕ → Depth}
set_option synthInstance.maxSize 1024

def decorrelates (s : ℝ) (A : Setup) (q : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ e : ℕ, 0 < e → ∀ᶠ n in atTop, ∀ ρ, Region e q n ρ →
    ∀ᶠ m : ℕ in atTop, ∀ f : draw n s m → ℝ, (∀ o, |f o| ≤ 1) →
    (lot n s ρ A.p m).E f = 0 →
    |(lot n s ρ A.p m).E (fun o => f o * refDensity A 0 o)| ≤ ε

theorem decorrelation (u : Matched s A β q) (v : TrialLimit s Q) :
    decorrelates s A (max q Q) := by
  intro ε d e p
  have g : 0 < ε/18 := by positivity
  obtain ⟨γ,y,l₀,γ₀,_⟩ := small_factor g zero_lt_one (tollFactor A s β+6)
  have b : 1 < A.B := lt_of_lt_of_le (by decide) u.1.2.1
  obtain ⟨h,k,K,j,C,a,δ,η,f,x,l₁,c,w⟩ :=
    precision_exists s β b u.1.2.2.1 g y l₀ (representation u.1 v y)
  obtain ⟨τ,T,N,_,i,z⟩ := tag_comparison u x l₁ 0 (threshold A h k K)
  filter_upwards [prepare_experiments i p (Q := Q) (f e p) N,
    storm_small A.B A.r s A.p,logSide_top.eventually (eventually_ge_atTop 1),
    logSide_top.eventually (eventually_ge_atTop (4/γ^2)),
    V_limit.eventually (eventually_ge_atTop (1/γ))] with n u₀ e₀ r₀ q₀ t₀
  intro ρ y₀
  obtain ⟨y₁,_,f₁⟩ := u₀ ρ y₀
  have d₁ : 4/logSide n ≤ γ^2 := by
    rw [div_le_iff₀' (by linarith : 0 < logSide n)]
    exact (div_le_iff₀ (by positivity)).mp q₀
  have d₂ : 1/V n ≤ γ := by
    rw [div_le_iff₀' (V_pos n)]
    exact (div_le_iff₀ y).mp t₀
  filter_upwards [f₁] with m hm
  intro F vF zF
  obtain ⟨l,a₁,a₂⟩ := hm
  obtain ⟨R,r,_,h₀,h₁⟩ := z y₁ y₁ a₁ a₁ 0 (label F) (label_invariant F)
    (label_small vF) (label_zero zF)
  obtain ⟨j,g₀⟩ := tilt_score a₂.1 a₂.1 c r h₀ h₁ x u.1.2.2.2.2.1.le
  let μ := lot n s ρ A.p m
  let Y := (rooted μ).E (fun x => F x.1 * smoothed A l 0 h j x)
  have t : |Y| ≤ 2*feeBudget A s β h k K C a δ η := by
    dsimp only [tilt,team,pooled] at g₀
    rw [half_E] at g₀
    change |(Y+Y)/2| ≤ _ at g₀
    rwa [add_self_div_two] at g₀
  have a₃ := abs_le.mp (a₂.1.tag_income y d₁ 0 j vF)
  have a₄ := abs_le.mp (reference_gap_tag a₁.1 e₀ vF)
  rw [abs_le] at t ⊢
  unfold Y μ at t
  constructor <;> linarith only [γ₀,w,y,t,a₃,a₄,d₂]
end Panel
end Gap.Sync

end PD3
