module

public import PD3.MatchCalm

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

variable {β σ a τ : ℝ} {q N e r : ℕ} {T : ℕ → Depth}

def good (A : Setup) (β ρ τ : ℝ) (T : ℕ → Depth) (N : ℕ)
    (l : List (Indices 3 n s m)) :=
  Funded A β ρ l ∧ ∀ R ≤ N,
    (rooted (lot n s ρ A.p m)).prob (fun x => ¬readySite A l (T R) (R+3) x) ≤ τ

def Regular (s : ℝ) (A : Setup) (β τ : ℝ) (q : ℕ) (T : ℕ → Depth) :=
  ∀ N e : ℕ, 0 < e → ∀ᶠ n in atTop, ∀ ρ, Region e q n ρ →
    ∀ᶠ m in atTop, ∃ l : List (Indices 3 n s m), good A β ρ τ T N l

theorem regularity (v : Matched s A β q) (p : 0 < τ) :
    ∃ T : ℕ → Depth, Regular s A β τ q T := by
  choose T g using fun R : ℕ => site_choice v p (R+3)
  refine ⟨T,fun N e h => ?_⟩
  have x := (eventually_all_finset (range (N+1))).mpr fun R _ => g R e
  filter_upwards [x,v.1.2.2.2.2.2.1 e h] with n y f
  intro ρ u
  have z := (eventually_all_finset (range (N+1))).mpr fun R w => y R w ρ u
  filter_upwards [z,f ρ u] with m t a
  obtain ⟨l,b⟩ := a
  exact ⟨l,b,fun R r => t R (mem_range.mpr (by omega)) l b⟩

def depthBox (T : ℕ → Depth) (K R : ℕ) :=
  (T R).span (R+3) + (T R).step + 1 + K

def Agree (P : Panel Ω s m) (D : Depth) (R K : ℕ) (a β : ℝ) (α : Fin 3) :=
  8 ≤ R ∧ R+K ≤ P.width ∧ P.ClearFor D (R+3) ∧ P.Near (R+3) ∧
    P.prob.prob (fun ω => ¬P.keep ω) ≤ a^4/2 ∧
    P.prob.E (P.effect α (R/8)) ≤ volume (R/8) * (a * price P.setup s β)

def Testable (s : ℝ) (A : Setup) (β τ a : ℝ) (T : ℕ → Depth) (K r N : ℕ) :=
  ∀ {n t m : ℕ} {ρ σ : ℝ} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)},
    N ≤ n → N ≤ t → good A β ρ τ T N l → good A β σ τ T N L → ∀ α : Fin 3,
    ∃ R : ℕ, r ≤ R ∧ R ≤ N ∧
      (team A ρ σ l L (depthBox T K R) (readyPair A l L (T R) (R+3))).Agree (T R) R K a β α

theorem comparison (y : Matched s A β q) (p : 0 < a) (z : a ≤ 1) (K r : ℕ) :
    ∃ (τ : ℝ) (T : ℕ → Depth) (N : ℕ),
      0 < τ ∧ Regular s A β τ q T ∧ Testable s A β τ a T K r N := by
  have b := y.1.2.2.2.2.1
  have x : 0 < accuracy a := by unfold accuracy; positivity
  obtain ⟨ε,u,w⟩ := profile_windows A b x
  let τ := min ε (a^4/2)
  have v : 0 < τ := by unfold τ; positivity
  obtain ⟨T,h⟩ := regularity y v
  obtain ⟨d,j⟩ := eventually_atTop.1 (roomy_top β p)
  obtain ⟨N,f⟩ := w (depthBox T K) (max d r)
  refine ⟨τ,T,N,v,h,?_⟩
  intro n t m ρ σ l L g i c e α
  have prob (R : ℕ) (u : R ≤ N) := pair_prob (c.2 R u) (e.2 R u)
  obtain ⟨R,k,o,Q⟩ := f g i c.1 e.1 α (fun R => readyPair A l L (T R) (R+3))
    (fun R _ b => (prob R b).trans (min_le_left ..))
  have d₀ := j R (le_of_max_le_left k)
  have t₁ := prob R o |>.trans (min_le_right ..)
  have m₀ : (T R).span (R+3) ≤ depthBox T K R := by unfold depthBox; omega
  have m₁ : (T R).step+1 ≤ depthBox T K R := by unfold depthBox; omega
  obtain ⟨a₁,a₂⟩ := ready_pair (A := A) (ρ := ρ) (σ := σ) (l := l) (L := L) m₀ m₁ Q.1 Q.2.1
  refine ⟨R,le_of_max_le_right k,o,d₀.1,?_,a₁,a₂,t₁,
    flat_effect a₁ a₂ c.1 e.1 b.le p z d₀ Q t₁⟩
  change R+K ≤ depthBox T K R
  unfold depthBox Depth.span
  omega

end Panel
end Gap.Sync

end PD3
