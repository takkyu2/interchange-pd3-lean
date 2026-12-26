module

public import PD3.PriceTest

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

open CurrentBand Canopy Wind Marks
namespace Price
variable {q e h i : ℕ} {β ε δ : ℝ} {w : ℕ → ℝ}
set_option synthInstance.maxSize 1024

open Panel
variable {K : ℝ} {Q : ℕ}

theorem Scale.log : Scale logSide :=
  ⟨slow_log,logSide_top.eventually (eventually_ge_atTop 1)⟩

def cap (w : ℕ → ℝ) (n : ℕ) := (|w n|+1)*logSide n

theorem cap_big (w : ℕ → ℝ) (p : 0 < ε) (q : 0 < δ) :
    ∀ᶠ n in atTop, 0 < cap w n ∧
    cap w n * (1/(cap w n * logSide n)) ≤ δ ∧ w n/(ε^3*cap w n^2) ≤ ε := by
  filter_upwards [logSide_top.eventually (eventually_ge_atTop 1),
    logSide_top.eventually (eventually_ge_atTop (1/δ)),
    logSide_top.eventually (eventually_ge_atTop (1/ε^4))] with n a b c
  have d : 1 ≤ |w n|+1 := le_add_of_nonneg_left (abs_nonneg _)
  have z : 0 < logSide n := by linarith
  have h : 0 < cap w n := by unfold cap; positivity
  refine ⟨h,?_,?_⟩
  · rw [mul_one_div,div_le_iff₀ (by positivity),mul_left_comm]
    exact le_mul_of_one_le_right h.le ((div_le_iff₀' q).mp b)
  have v : w n ≤ cap w n := (le_abs_self _).trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) a))
  have x := (div_le_iff₀ (by positivity : 0 < ε^4)).mp
    (c.trans (le_mul_of_one_le_left z.le d))
  rw [div_le_iff₀ (by positivity)]
  exact v.trans ((le_mul_of_one_le_right h.le x).trans_eq (by unfold cap;ring))

def Sharp (s K : ℝ) (A : Setup) :=
  ∀ w : ℕ → ℝ, Polylog w → ∃ Q, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ρ, Region 1 Q n ρ →
    ∀ᶠ m in atTop, ∀ H Z : draw n s m → ℝ,
    let μ := lot n s ρ A.p m
    (∀ o, 0 ≤ H o) → μ.E (fun o => Z o^4) ≤ w n →
    μ.E (fun o => min (H o) (cap w n) * Z o) ≤
      μ.E (fun o => min (H o) (cap w n) * refDensity A 0 o) →
    WeakTest μ K ε H Z

theorem BoundedApprox.sharp (u : BoundedApprox s A) (k : 0 ≤ K)
    (g : Concentrates s A Q K) : Sharp s K A := by
  obtain ⟨a,b⟩ := u
  intro w v
  have t : Scale (cap w) := (scale_abs v).mul Scale.log
  obtain ⟨P,y⟩ := b _ (t.mul Scale.log)
  refine ⟨max P Q,fun ε p => ?_⟩
  obtain ⟨c,δ,h,d,r⟩ := choose_test p a
  filter_upwards [y,g δ d 1 zero_lt_one,cap_big w p d,
    logSide_top.eventually (eventually_ge_atTop 1)] with n i l j e
  intro ρ z
  filter_upwards [i ρ (weaker z e (le_max_left ..)),l ρ (weaker z e (le_max_right ..))]
    with m v₀ t₀ H Z
  intro μ h₀ f g₀
  have x := j.1
  exact weighted (v₀ 0) p h k x h₀ g₀
    ((div_le_div_of_nonneg_right f (by positivity)).trans j.2.2) t₀ j.2.1 r

theorem sharp :
    ∀ᶠ s in atTop, ∃ (A : Setup) (β K : ℝ) (q : ℕ),
      Suitable s A β q ∧ Physical s K ∧ Sharp s K A := by
  filter_upwards [suitable,trial_limit,pin_mean_limit] with s z y x
  obtain ⟨A,β,q,u⟩ := z
  obtain ⟨Q,v⟩ := y
  obtain ⟨K,_,_,k,_,p,_⟩ := x
  exact ⟨A,β,K,q,u,p,u.bound.sharp p.2.1.le (ref_concentration u.1 v k)⟩

end Price
end Gap.Sync

end PD3
