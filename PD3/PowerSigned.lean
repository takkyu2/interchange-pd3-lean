module

public import PD3.PowerReturn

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

def traceError := omitted c P ρ g w p good + traceSize c P ρ g w p good

variable {ρ} (q : ∀ i, 0 ≤ ρ i)
include q

theorem traceError_pos : 0 ≤ traceError c P ρ g w p good :=
  add_nonneg (qpos q _) (qpos q _)

theorem signed_charge :
    signed c P ρ g w ^ (e+1) ≤
      4 * (restoredDot c P ρ g w p good e - fullDot c P ρ g w p good e) +
      4 * returnPower e * cycles c P ρ g w ^ (e+1) +
      4 * (total c P ρ g w ^ e * traceError c P ρ g w p good) := by
  have x := signed_pos c P g w q
  have y := cycles_pos c P g w q
  have z := arcs_pos c P g w q
  have k := mul_le_mul_of_nonneg_left (kept_upper c P ρ g w p good q) (pow_nonneg x e)
  have j := mul_le_mul_of_nonneg_left
    (pair_upper q (closedFlow c P g w) (traces c P g w p good)) (pow_nonneg x e)
  change fullDot c P ρ g w p good e ≤
    signed c P ρ g w ^ e * (signed c P ρ g w/4 + traceSize c P ρ g w p good) at j
  have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x
    ((le_add_of_nonneg_right y).trans (le_add_of_nonneg_right z)) e)
    (traceError_pos c P g w p good q)
  change _ ≤ total c P ρ g w ^ e * _ at t
  unfold traceError at t ⊢
  rw [pow_succ]
  have u := power_absorb e x y
  rw [pow_succ (signed ..)] at u
  linarith only [u,k,j,t,radial_sum c P g w p good e q]

theorem signed_moment (a : ∀ i, Conserved c (g i)) :
    (joint p).E (fun w => signed c P ρ g w ^ (e+1)) ≤
      4 * returnPower e * (joint p).E (fun w => cycles c P ρ g w ^ (e+1)) +
      4 * (joint p).E (fun w => total c P ρ g w ^ e * traceError c P ρ g w p good) := by
  refine ((joint p).mono fun w => signed_charge c P g w p good e q).trans_eq ?_
  rw [Law.add,Law.add,Law.const_mul,Law.const_mul,Law.const_mul,Law.sub,
    radial_identity c P ρ g p good e a,sub_self,mul_zero,zero_add]

end Current.Moment

end PD3
