module

public import PD3.ProductEnergy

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


variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}

variable {t : ℕ}

variable {d T : ℕ}

def squareLoss (B j R r t : ℕ) (K low : ℝ) :=
  2*Tent.centerLoss t*spatialLoss B j R r K low + 54*anchorLoss B j R r t K low

def productLoss (B j R r t : ℕ) (K low : ℝ) :=
  2*spatialLoss B j R r K low + 432*squareLoss B j R r t K low

theorem bundle_nonneg (B j R r t : ℕ) (p : 0 ≤ K) (y : 0 < low) :
    0 ≤ squareLoss B j R r t K low ∧ 0 ≤ productLoss B j R r t K low := by
  have := anchor_nonneg B j R r t y p
  have := (losses B j R r t p y).2.1
  have := Tent.center_pos t
  unfold productLoss squareLoss
  constructor <;> positivity

theorem mass_scalar {S A : ℝ} (p : 0 ≤ S) (q : 0 ≤ A) (d T : ℕ) :
    S*T^2 + 54*T^3*(A/d) ≤ (S+54*A)*(T^2+T^3/d) := by
  simp only [div_eq_mul_inv]
  linarith only [show 0 ≤ S*(T:ℝ)^3*(d:ℝ)⁻¹ by positivity,
    show 0 ≤ A*(T:ℝ)^2 by positivity]

theorem product_scalar {L S : ℝ} (q : 0 ≤ S) (b : 0 < T) (d : ℕ) :
    2*(1/T:ℝ)*S + 432/(T:ℝ)^3*(L*(T^2+T^3/d)) ≤
      (2*S+432*L) * (1/T+1/d) := by
  have h : 432/(T:ℝ)^3*(L*(T^2+T^3/d)) = 432*L*(1/T+1/d) := by
    simp only [div_eq_mul_inv (b := (d:ℝ))]
    field_simp
  rw [h]
  simp only [div_eq_mul_inv]
  linarith only [show 0 ≤ S * (d:ℝ)⁻¹ by positivity]

theorem average_scalar {L : ℝ} (p : 0 ≤ L) (b : 0 < T) (w : T ≤ N)
    (z : 0 < d) :
    (1/T:ℝ) * (L*(T^2+T^3/d)) ≤ 2*L*N^2 := by
  have a : (1:ℝ) ≤ T := by exact_mod_cast Nat.succ_le_of_lt b
  have e : (1:ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt z
  have v : (T:ℝ)^2 ≤ (N:ℝ)^2 := by gcongr
  have h : (1/T:ℝ)*(L*(T^2+T^3/d)) = L*(T+T^2/d) := by field_simp
  rw [h]
  have l : (T:ℝ)+(T:ℝ)^2/d ≤ 2*(N:ℝ)^2 := by
    linarith only [v,div_le_self (sq_nonneg (T:ℝ)) e,le_self_pow₀ a (by decide : 2 ≠ 0)]
  exact (mul_le_mul_of_nonneg_left l p).trans_eq (by ring)

end Layout
end Probe
end Gap

end PD3
