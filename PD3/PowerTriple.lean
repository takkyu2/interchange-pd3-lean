module

public import PD3.PowerDecompose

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

def interaction := cycleInteraction c P ρ g w e + arcInteraction c P ρ g w e

def remainder (M : (G → Bool) → ℝ) :=
  total c P ρ g w ^ e * (traceError c P ρ g w p good + refSize c P ρ g w p good + M w)

def combinePower (e : ℕ) := (2:ℝ)^(e+1)*2^(e+1)

theorem combinePower_pos (e : ℕ) : 1 ≤ combinePower e :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))

theorem triple_power {x y z : ℝ} (u : 0 ≤ x) (v : 0 ≤ y) (r : 0 ≤ z) :
    (x+y+z)^(e+1) ≤
      combinePower e * (x^(e+1) + (y^(e+1) + z^(e+1))) := by
  have a := power_pair (x+y) z (e+1) (by positivity) r
  have b := power_pair x y (e+1) u v
  have h := le_mul_of_one_le_left (pow_nonneg r (e+1)) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    (n := e+1))
  rw [combinePower,mul_assoc]
  exact a.trans (mul_le_mul_of_nonneg_left (by linarith only [b,h]) (by positivity))

variable {ρ} (q : ∀ i, 0 ≤ ρ i)
include q

omit [Fintype G] in
theorem split_total :
    cycles c P ρ g w ^ (e+1) + arcs c P ρ g w ^ (e+1) ≤
      diagonal c P ρ g w e + splitFactor e * interaction c P ρ g w e := by
  refine (add_le_add (power_decompose (internal (c.perm w) P) (cycleSize c ρ g w) e
      (fun _ _ => qpos q _))
    (power_decompose P (arcSize c P ρ g w) e (fun _ _ => qpos q _))).trans_eq ?_
  unfold interaction diagonal cycleInteraction arcInteraction cycles arcs
  ring

theorem interaction_bound {M : (G → Bool) → ℝ}
    (a : ∀ i, Conserved c (g i))
    (m : ∀ w, 0 < (joint p).mass w → 0 ≤ M w)
    (u : ∀ w, 0 < (joint p).mass w → ∀ A ⊆ P, A.card ≤ e →
      conditional c P ρ g w p A ≤ M w) :
    (joint p).E (fun w => interaction c P ρ g w e) ≤
    (joint p).E (fun w => remainder c P ρ g w p good e M) := by
  simp only [interaction,Law.add]
  refine (add_le_add (cycle_interaction c P g p good e q a)
    (arc_interaction c P ρ g p e q m u)).trans ?_
  rw [← Law.add]
  apply Law.mono
  intro w
  rw [remainder,traceError]
  linarith only [mul_nonneg (pow_nonneg (total_pos c P g w q) e)
    (show 0 ≤ traceSize c P ρ g w p good from qpos q _)]

end Current.Moment

end PD3
