module

public import PD3.MatchTune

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

def experiments (A : Setup) (s β τ γ ρ : ℝ) (T : ℕ → Depth) (N h n : ℕ) :=
  N ≤ n ∧ (∀ R ≤ N, 2*depthBox T 0 R < side n) ∧
  ∀ᶠ m : ℕ in atTop, ∃ l : List (Indices 3 n s m),
    good A β ρ τ T N l ∧ Represents A β ρ γ h l

theorem prepare_experiments (a : Regular s A β τ q T) (d : 0 < e)
    (v : ∀ᶠ n in atTop, ∀ ρ, Region e (max q Q) n ρ →
      ∀ᶠ m : ℕ in atTop, ∀ l : List (Indices 3 n s m), Funded A β ρ l →
        Represents A β ρ γ h l) (N : ℕ) :
    ∀ᶠ n in atTop, ∀ ρ, Region e (max q Q) n ρ → experiments A s β τ γ ρ T N h n := by
  have t := (eventually_all_finset (range (N+1))).mpr (fun R _ =>
    eventually_gt_atTop (2*depthBox T 0 R))
  filter_upwards [a N e d,v,eventually_ge_atTop N,t,
    logSide_top.eventually (eventually_ge_atTop 1)] with n y z f g p
  intro ρ j
  refine ⟨f,fun R m => ?_,?_⟩
  · have := g R (mem_range.mpr (by omega))
    unfold side
    omega
  filter_upwards [y ρ (weaker j p (le_max_left ..)),z ρ j] with m u w
  obtain ⟨l,a⟩ := u
  exact ⟨l,a,w l a.1⟩

def RateCauchy (s : ℝ) (Q : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ e : ℕ, 0 < e → ∃ N, ∀ n ≥ N, ∀ t ≥ N,
    ∀ ρ σ, Region e Q n ρ → Region e Q t σ →
      |Pin.mean s ρ n 0 - Pin.mean s σ t 0| ≤ ε

theorem joint_rates (u : Matched s A β q) (v : TrialLimit s Q) :
    RateCauchy s (max q Q) := by
  intro ε d e p
  have g : 0 < ε/18 := by positivity
  obtain ⟨γ,y,l₀,γ₀,_⟩ := small_factor g zero_lt_one (tollFactor A s β+6)
  have b : 1 < A.B := lt_of_lt_of_le (by decide) u.1.2.1
  obtain ⟨h,k,K,j,C,a,δ,η,f,x,l₁,c,w⟩ :=
    precision_exists s β b u.1.2.2.1 g y l₀ (representation u.1 v y)
  obtain ⟨τ,T,N,_,i,z⟩ := comparison u x l₁ 0 (threshold A h k K)
  obtain ⟨M,m₀⟩ := eventually_atTop.1 (prepare_experiments i p (Q := Q) (f e p) N)
  refine ⟨M,fun n g₁ t g₂ ρ σ h₁ h₂ => ?_⟩
  obtain ⟨y₁,e₁,f₁⟩ := m₀ n g₁ ρ h₁
  obtain ⟨y₂,e₂,f₂⟩ := m₀ t g₂ σ h₂
  obtain ⟨m,⟨L,i₁,i₂⟩,J,j₁,j₂⟩ := (f₁.and f₂).exists
  obtain ⟨R,r,r',a⟩ := z y₁ y₂ i₁ j₁ 0
  exact (two_rates i₂ j₂ c r (e₁ R r') (e₂ R r') a x u.1.2.2.2.2.1.le).trans
    (by linarith only [γ₀,w])

theorem rate_cauchy : ∀ᶠ s : ℝ in atTop, ∃ q : ℕ, RateCauchy s q := by
  filter_upwards [matched,trial_limit] with s t r
  obtain ⟨_,_,_,a⟩ := t
  obtain ⟨_,b⟩ := r
  exact ⟨_,joint_rates a b⟩

end Panel
end Gap.Sync

end PD3
