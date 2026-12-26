module

public import PD3.PowerTriple

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {ι : Type} [Fintype ι] (c : Wiring S G) (P : Finset S)
  (ρ : ι → ℝ) (g : ι → S → S → ℝ) (w : G → Bool)
variable (p : G → Law Bool) (good : (G → Bool) → Prop) (e : ℕ)

def master (e : ℕ) := combinePower e *
  ((4*returnPower e+1)*(1+splitFactor e)+4)

theorem master_one (e : ℕ) : 1 ≤ master e := by
  have h := returnPower_pos e
  have k := splitFactor_pos e
  exact one_le_mul_of_one_le_of_one_le (combinePower_pos e) (by nlinarith)

theorem compose {u v x r F : ℝ} (F₀ : 0 ≤ F) (r₀ : 0 ≤ r)
    (h : u ≤ combinePower e * (x+v))
    (y : v ≤ F + splitFactor e * r)
    (z : x ≤ 4*returnPower e*v + 4*r) :
    u ≤ master e * (F+r) := by
  have c := returnPower_pos e
  have d := splitFactor_pos e
  have j := zero_le_one.trans (combinePower_pos e)
  rw [master,mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ j)
  have k := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 4*returnPower e + 1)
  linarith only [k,z,mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4*returnPower e+1) d) F₀,
    mul_nonneg (by positivity : 0 ≤ 4*returnPower e+1) r₀,F₀]

variable {ρ} (q : ∀ i, 0 ≤ ρ i)
include q

theorem remainder_nn {M : (G → Bool) → ℝ} (m : 0 ≤ M w) :
    0 ≤ remainder c P ρ g w p good e M :=
  mul_nonneg (pow_nonneg (total_pos c P g w q) _)
    (add_nonneg (add_nonneg (traceError_pos c P g w p good q) (refSize_pos c P ρ g w p good q)) m)

theorem trace_le {M : (G → Bool) → ℝ} (m : 0 ≤ M w) :
    total c P ρ g w ^ e * traceError c P ρ g w p good ≤ remainder c P ρ g w p good e M :=
  mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (refSize_pos c P ρ g w p good q)).trans
    (le_add_of_nonneg_right m)) (pow_nonneg (total_pos c P g w q) e)

end Current.Moment

end PD3
