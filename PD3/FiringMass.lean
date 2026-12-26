module

public import PD3.CountTail

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current
variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]

omit [Fintype G] in
theorem measured_mass (c : Wiring S G) (P : Finset S) (g : S → S → ℝ) (w : G → Bool) :
    measured c P g w ≤ 3*(∑ z, |row c g w z|)^2 := by
  let U := ∑ z, |row c g w z|
  have h : ∑ z ∈ dead (c.perm w) P, |row c g w z| ≤ U :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
  have a : |deadFlow c P g w| ≤ U := (abs_sum_le_sum_abs ..).trans h
  have e : ∑ C ∈ internal (c.perm w) P, |totalFlow c g C w| ≤ U := by
    rw [← internal_sum] at h
    exact (sum_le_sum (fun _ _ => abs_sum_le_sum_abs ..)).trans h
  have m : deadSquares c P g w ≤ U^2 := (square_mass _ _).trans
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) e _)
  have v := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at v
  have b : arcSum (c.perm w) P g ≤ U^2 := arcs_le_mass ..
  change _ ≤ 3*U^2
  unfold measured
  linarith only [b,m,v]
end Current

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Wind
open Current Canopy Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  (S : Schedule I X) (p : I → Law Bool) {q t m : ℝ}

open Real
variable {low d s : ℝ}

variable {f : I → ℝ}

theorem firing_mass (b : ∀ i, |f i| ≤ 1) (w : I → Bool) :
    ∑ z, |row S.circuit.wiring (GateCharge.spatial S.circuit f) w z| ≤
      2 * (Flags.count univ w:ℝ) := by
  rw [Fintype.sum_prod_type,Flags.count,← Flags.sum_mark,mul_sum]
  apply sum_le_sum
  intro i _
  rw [GateCharge.pair_sum S.circuit (i := i) _ (fun x h => by
    simp [row,GateCharge.spatial,GateCharge.weight,GateCharge.signed,(not_or.mp h).1,(not_or.mp h).2])]
  cases e : w i <;> simp [row,GateCharge.weight,Circuit.wiring,Circuit.action,e,
    GateCharge.spatial,GateCharge.signed,(S.circuit.edge i).ne,(S.circuit.edge i).ne.symm]
  linarith [b i]

theorem power_count (D : Probe I X) (b : ∀ i, |f i| ≤ 1) (w : I → Bool) :
    D.power f w ≤ 12*(Flags.count univ w:ℝ)^2 := by
  refine (measured_mass ..).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (firing_mass D.C b w) _)
      (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_)
  ring

end Wind
end Gap

end PD3
