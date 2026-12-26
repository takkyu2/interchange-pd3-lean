module

public import PD3.ResolLamp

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


open Current.Resol

variable {q δ ε β γ ρ : ℝ} {o u : Environment I}
  {f : I → ℝ} {T : ℕ} {x y : X}

def leakMass (G : Ground X) (l : List I) (K low q : ℝ) (H r : ℕ) (x : X) (T : ℕ) :=
  ∑ y ∈ ball G x (T+H), (ensemble I q low).prob (D.leak G l K low H r y)

def slopePrice (V K ρ ε : ℝ) (T H r : ℕ) (B : ℝ) :=
  screenCost V (T+H) (r+1) (lampPrice K ρ T)
    (nearPrice V K ε) (farPrice V K ε) B

def earlyPrice (V K ρ γ ε : ℝ) (T H r : ℕ) (B : ℝ) :=
  2 * ((1+K)*V / γ)^2 + 2*(Real.log γ - Real.log ρ)^2 *
    (slopePrice V K ρ ε T H r B / ρ^2)

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] in
theorem spread_scale {Ω : Type} [Fintype Ω] (μ : Law Ω) (c : ℝ) (F : Ω → ℝ) :
    spread μ (fun w => c * F w) = c^2 * spread μ F := by
  simp only [Resol.spread,Law.const_mul,← mul_sub,mul_pow,Law.const_mul]

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] in
theorem spread_nonneg {Ω : Type} [Fintype Ω] (μ : Law Ω) (F : Ω → ℝ) :
    0 ≤ spread μ F := μ.nonneg_E fun _ => sq_nonneg _

variable (C : Chart 3 N G) (n : 0 ≤ K) (d : 0 < T) (j₁ : T ≤ N)
    (b : ∀ i, |f i| ≤ 1) (a : D.Axial G N f)
    (p : 0 < ρ) (t : tight ρ ε H) (g : 2*H+2 ≤ r)

include C n d j₁ b a p t g
theorem slope_variance (l : List I) (q low : ℝ) (x : X) (e : ρ ≤ β) :
    spread (ensemble I q low) (D.atSlope G l K low f (Tent.weight G T x) β) ≤
    slopePrice (vol X) K ρ ε T H r (D.leakMass G l K low q H r x T) / ρ^2 := by
  let φ := Tent.weight G T x
  let μ := ensemble I q low
  obtain ⟨i,v,u⟩ := D.lamp_control C n d j₁ b a p t g l low x e
  have := t.1
  have m := D.spread_field C q low x (T+H) (r+1)
    (D.glowing G l K low β f φ) (D.leak G l K low H r)
    (by unfold lampPrice; positivity) (by unfold nearPrice vol; positivity)
    (by unfold farPrice vol; positivity) i v u
  simp only [slope_sum,spread_scale] at m
  rw [le_div_iff₀' (by positivity : 0 < ρ^2)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le e _) (spread_nonneg ..)).trans m

theorem early_variance (l : List I) (q low : ℝ) (x : X) (e : ρ < γ) :
    spread (ensemble I q low) (D.atRate G l K low f (Tent.weight G T x) ρ) ≤
    earlyPrice (vol X) K ρ γ ε T H r (D.leakMass G l K low q H r x T) := by
  let φ := Tent.weight G T x
  let μ := ensemble I q low
  have u := p.trans e
  obtain ⟨β,hβ,k⟩ := spread_mean μ
    (D.atRate G l K low f φ) (D.atSlope G l K low f φ)
    p e (fun w _ _ j => D.atRate_deriv G l K low f φ w j)
  refine k.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left (D.slope_variance C n d j₁ b a p t g l q low x hβ.1.le)
      (by positivity)))
  apply (spread_le _ _ 0).trans
  refine (μ.mono (g := fun _ => ((1+K)*vol X / γ)^2) (fun w => ?_)).trans_eq (μ.const _)
  rw [sub_zero,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (D.shield_bound w (by unfold vol; positivity)
    (fun j => Window.top_trace j u d b x)) _

end Probe
end Gap

end PD3
