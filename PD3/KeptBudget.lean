module

public import PD3.ObservationBudget

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


variable {C : Chart 3 N G} {q : ℝ} {s : X → X} {f : I → ℝ}
  {T t τ d : ℕ} {good : (I → Bool) → Prop}

open Layout
variable {w u : I → Bool}

namespace Window
variable {D} (C : Chart 3 N G) (v : D.Window G l h K low)
  (a : proper N B J j R r q)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)

include v a b top endp line

theorem kept_whole (w : I → Bool) :
    kept D.C₀.wiring D.p D.P (D.openCloud C B J R r q l)
      (GateCharge.spatial D.C₀ f) w ≤
    wholePrice N B j R r t τ K low *
      (vol X + D.totalModes G f τ w + D.largeMode f w/d) := by
  by_cases m : Accept D.C₀.wiring D.p D.P (D.openCloud C B J R r q l)
      (dead (D.C₀.wiring.perm w) D.P) w
  · obtain ⟨u,p,g,s⟩ := m.witness
    obtain ⟨z,k⟩ := g.layout a
    obtain ⟨d₁,d₂⟩ := D.same_modes G f τ s
    rw [kept_eq _ _ _ _ _ _ s p g,← d₁,← d₂]
    exact k.whole_rate (v.wired p) b top endp line
  rw [kept,selected,ind_false m,zero_mul]
  have := (prices_nonneg N B j R r t τ K low).1
  have := D.totalModes_nonneg G f τ w
  have := D.largeMode_nonneg f w
  unfold vol
  positivity

theorem kept_band (w : I → Bool) (e : 16*T ≤ N) (k : T ≤ 2^t) (g : d ≤ T) :
    (∑ x, kept D.C₀.wiring D.p D.P (D.openCloud C B J R r q l)
      (D.test f (Tent.weight G T x)) w) ≤
    bandPrice B j R r t τ K low *
      (vol X + D.totalModes G f τ w/d + D.largeMode f w/N) := by
  by_cases m : Accept D.C₀.wiring D.p D.P (D.openCloud C B J R r q l)
      (dead (D.C₀.wiring.perm w) D.P) w
  · obtain ⟨u,p,c,s⟩ := m.witness
    obtain ⟨z,j'⟩ := c.layout a
    obtain ⟨d₁,d₂⟩ := D.same_modes G f τ s
    rw [sum_congr rfl (fun x _ => kept_eq _ _ _ _ (D.test f (Tent.weight G T x)) _ s p c),
      ← d₁,← d₂]
    exact j'.band_rate (v.wired p) b top endp line e k g
  simp only [kept,selected,ind_false m,zero_mul,sum_const_zero]
  have := (prices_nonneg N B j R r t τ K low).2
  have := D.totalModes_nonneg G f τ w
  have := D.largeMode_nonneg f w
  unfold vol
  positivity

end Window
end Probe
end Gap

end PD3
