module

public import PD3.TagCost
public import PD3.TagZero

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

theorem tilt_ceiling (u : Funded A β ρ l) (v : Funded A β σ L)
    (f : TagFlat (pooled n t s ρ σ A.p m) (profile A l L α) tag ok R H τ)
    (e : Close R 0 z) :
    let P := tilt tag A ρ σ l L H ok
    P.prob.E (P.ceiling α z) ≤ 48*R*τ + 2*(β+2) := by
  dsimp only
  unfold ceiling
  rw [Law.add,Law.const_mul,avg_total]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (spread_mean u v H ok α z) zero_le_two)
  unfold mix
  change norm₁ (pooled n t s ρ σ A.p m)
    (filtered (pooled n t s ρ σ A.p m) (team A ρ σ l L H ok).window ok tag
      ((team A ρ σ l L H ok).slopeAt α z)) ≤ _
  rw [team_window,team_slope]
  exact f.2.2 z e

theorem tilt_flat (g : (tilt tag A ρ σ l L H ok).ClearFor D (R+3))
    (q : (tilt tag A ρ σ l L H ok).Near (R+3))
    (u : Funded A β ρ l) (v : Funded A β σ L) (hb : 0 ≤ β)
    (p : 0 < a) (z : a ≤ 1) (r : Roomy β a R)
    (f : TagFlat (pooled n t s ρ σ A.p m) (profile A l L α) tag ok R H (accuracy a))
    (e : (pooled n t s ρ σ A.p m).prob (fun x => ¬ok x) ≤ a^4/2) :
    let P := tilt tag A ρ σ l L H ok
    P.prob.E (P.effect α (R/8)) ≤ volume (R/8) * (a * price A s β) := by
  have y := r.1
  have w : 0 < R := by omega
  refine tilt_effect (from_breach g q (by omega) (by positivity) ?_ e) g u v hb p z y r.2.1
  intro i h
  refine (mul_le_mul_of_nonneg_left (tilt_ceiling u v f h) zero_le_two).trans ?_
  have t := r.2.2
  unfold accuracy at t ⊢
  linarith only [t,mul_nonneg (by positivity : (0:ℝ) ≤ R) (pow_nonneg p.le 6)]

theorem tilt_ready (u : ∀ x, |tag x| ≤ 1) (h : D.span R ≤ H) (e : D.step+1 ≤ H)
    (x : 2*H < side n) (y : 2*H < side t) :
    let P := tilt tag A ρ σ l L H (readyPair A l L D R)
    P.ClearFor D R ∧ P.Near R := by
  refine ⟨⟨?_,h,e,fun z _ => u z⟩,?_⟩
  · rintro (w|w) k
    · exact ⟨(show readySite A l D R w from k).1,x⟩
    exact ⟨(show readySite A L D R w from k).1,y⟩
  rintro (w|w) k
  · exact (show readySite A l D R w from k).2
  exact (show readySite A L D R w from k).2

variable {q N e r : ℕ} {T : ℕ → Depth}

def TagTestable (s : ℝ) (A : Setup) (β τ a : ℝ) (T : ℕ → Depth) (K r N : ℕ) :=
  ∀ {n t m : ℕ} {ρ σ : ℝ} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)},
    N ≤ n → N ≤ t → good A β ρ τ T N l → good A β σ τ T N L → ∀ (α : Fin 3)
      (tag : Both n t s m → ℝ), Invariant walk tag → (∀ x, |tag x| ≤ 1) →
      (pooled n t s ρ σ A.p m).E tag = 0 →
    ∃ R : ℕ, r ≤ R ∧ R ≤ N ∧
      norm₁ (pooled n t s ρ σ A.p m) (avg (pooled n t s ρ σ A.p m)
        (view walk rawAt (depthBox T K R)) tag) ≤ a^4 ∧
      (tilt tag A ρ σ l L (depthBox T K R) (readyPair A l L (T R) (R+3))).Agree (T R) R K a β α

theorem tag_comparison (y : Matched s A β q) (p : 0 < a) (z : a ≤ 1) (K r : ℕ) :
    ∃ (τ : ℝ) (T : ℕ → Depth) (N : ℕ),
      0 < τ ∧ Regular s A β τ q T ∧ TagTestable s A β τ a T K r N := by
  have b := y.1.2.2.2.2.1
  have x : 0 < accuracy a := by unfold accuracy; positivity
  obtain ⟨ε,u,w⟩ := tag_profile A b x
  let τ := min ε (a^4/2)
  have v : 0 < τ := by unfold τ; positivity
  obtain ⟨T,h⟩ := regularity y v
  obtain ⟨d,j⟩ := eventually_atTop.1 (roomy_top β p)
  obtain ⟨N,f⟩ := w (depthBox T K) (max d r)
  let W := (range (N+1)).sup (depthBox T K)
  obtain ⟨J,tagged⟩ := tag_average A.p (by positivity : 0 < a^4) W
  refine ⟨τ,T,max N J,v,h,?_⟩
  intro n t m ρ σ l L g i c e α tag ht tb hm
  have prob (R : ℕ) (u : R ≤ max N J) := pair_prob (c.2 R u) (e.2 R u)
  obtain ⟨R,k,o,Q⟩ := f (le_of_max_le_left g) (le_of_max_le_left i) c.1 e.1 α tag ht tb (fun R => readyPair A l L (T R) (R+3))
    (fun R _ b => (prob R (le_trans b (le_max_left ..))).trans (min_le_left ..))
  have d₀ := j R (le_of_max_le_left k)
  have t₁ := prob R (le_trans o (le_max_left ..)) |>.trans (min_le_right ..)
  have m₀ : (T R).span (R+3) ≤ depthBox T K R := by unfold depthBox; omega
  have m₁ : (T R).step+1 ≤ depthBox T K R := by unfold depthBox; omega
  obtain ⟨a₁,a₂⟩ := tilt_ready tb (A := A) (ρ := ρ) (σ := σ) (l := l) (L := L) m₀ m₁ Q.1 Q.2.1
  refine ⟨R,le_of_max_le_right k,o.trans (le_max_left ..),
    tagged n (le_of_max_le_right g) t (le_of_max_le_right i) _
      (le_sup (f := depthBox T K) (mem_range.mpr (by omega : R < N+1))) s ρ σ m tag ht tb hm,d₀.1,?_,a₁,a₂,t₁,
    tilt_flat a₁ a₂ c.1 e.1 b.le p z d₀ Q t₁⟩
  change R+K ≤ depthBox T K R
  unfold depthBox Depth.span
  omega
end Panel
end Gap.Sync

end PD3
