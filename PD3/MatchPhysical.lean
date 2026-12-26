module

public import PD3.MatchLimit
public import PD3.Fluctuations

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

open Marks ProbabilityTheory
variable {K K' : ℝ}

theorem mean_phi (h : Tendsto (Marks.coeff s) atTop (𝓝 K)) :
    Tendsto (fun n => ∫ ω, Phi s n ω ∂law 3 s) atTop (𝓝 (K/2)) := by
  simpa only [Marks.coeff,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    using h.div_const 2

theorem physical_unique (p : Physical s K) (q : Physical s K') : K = K' := by
  obtain ⟨κ,_,v,k⟩ := p.2.2.2
  obtain ⟨κ',_,w,k'⟩ := q.2.2.2
  rw [v,w,tendsto_nhds_unique k k']

theorem lower_variance :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, Tendsto (Marks.coeff s) atTop (𝓝 K) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 7*K^2/24 - ε < variance (Phi s n) (law 3 s) := by
  filter_upwards [fluctuation_lower] with s h K t ε d
  filter_upwards [h 0 ε d,(tendsto_order.mp (t.pow 2)).1 _ (sub_lt_self _ d)] with n y p
  rw [pow_zero,one_mul] at y
  linarith

theorem physical_limits :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      Construction 3 s ∧ Ranked s ∧ PairLimit s ∧ MassLimit s ∧ NoMiddle s ∧
      ∃ K : ℝ, Physical s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧ LimitLaw K ∧
        Tendsto (fun n => ∫ ω, Phi s n ω ∂law 3 s) atTop (𝓝 (K/2)) ∧
        WindowLimit s K ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 7*K^2/24 - ε < variance (Phi s n) (law 3 s)) ∧
        (WindingLimit s K ↔ MomentUpper s (13*K^2/24) 2) := by
  obtain ⟨u,p,h⟩ := ranked_and_mass
  obtain ⟨v,y⟩ := eventually_atTop.1 ((eventually_ge_atTop u).and (pin_mean_limit.and
    (lower_variance.and scalar_winding_iff)))
  refine ⟨v,p.trans_le (y _ le_rfl).1,fun s e => ?_⟩
  obtain ⟨c,⟨K,q,k,_,_,ph,d,w⟩,j,t⟩ := y s e
  obtain ⟨f,_,m,a,b,r⟩ := h s c
  exact ⟨f,m,a,b,r,K,ph,fun _ z => physical_unique z ph,limit_law k.le,mean_phi d,w,
    j K d,((t K k.le).1.trans (and_iff_right d))⟩

theorem bare_two :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, Conclusions s K ↔ Pin.TwoPins s K := by
  filter_upwards [pin_mean_limit,positive_criteria] with s p h K
  obtain ⟨K',_,_,w,_,_,c,_⟩ := p
  rw [(h K).2.2.2.2]
  refine ⟨And.right,fun t => ⟨?_,t⟩⟩
  have a := ((h K).2.2.2.1.mpr t).2.coeff_limit
  rwa [tendsto_nhds_unique a c]

theorem two_sufficient :
    StrongTheorem ↔ ∀ᶠ s : ℝ in atTop, ∃ K : ℝ, Pin.TwoPins s K := by
  rw [Conduct.reduction]
  constructor
  · intro h
    filter_upwards [h] with s g
    obtain ⟨K,_,p⟩ := g
    exact ⟨K,p⟩
  intro h
  filter_upwards [h,positive_criteria,bare_two] with s g a b
  obtain ⟨K,y⟩ := g
  exact ⟨K,(a K).2.2.2.2.mp ((b K).mpr y)⟩

end Panel
end Gap.Sync

end PD3
