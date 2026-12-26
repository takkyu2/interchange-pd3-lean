module

public import PD3.PowerDelete

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {ι : Type} [Fintype ι] (c : Wiring S G) (P : Finset S)
  (ρ : ι → ℝ) (g : ι → S → S → ℝ) (w : G → Bool)
variable {x y : S} {U : Finset S} (e : ℕ) {l : ℝ}

def incident (l : ℝ) (x : S) :=
  arcSize c P ρ g w x ^ (e+1) +
    joinPrice e l * ((arcs c P ρ g w - arcSize c P ρ g w x)^e * arcSize c P ρ g w x)

variable (a : 0 ≤ l) (q : ∀ i, 0 ≤ ρ i)
include a q
omit [Fintype S] [Fintype G] in
theorem incident_nonneg (b : x ∈ P) : 0 ≤ incident c P ρ g w e l x := by
  have k : 0 ≤ arcSize c P ρ g w x := qpos q _
  have u : arcSize c P ρ g w x ≤ arcs c P ρ g w :=
    single_le_sum (f := arcSize c P ρ g w) (fun _ _ => qpos q _) b
  exact add_nonneg (pow_nonneg k _) (mul_nonneg (joinPrice_pos e a)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr u) e) k))

omit [Fintype S] [Fintype G] in
theorem fee_le (b : x ∈ P) (k : y ∈ P) :
    fee c P ρ g w e l x y ≤ incident c P ρ g w e l x + incident c P ρ g w e l y := by
  have v {r t : S} (u : r ∈ P) (z : t ∈ P) (j : t ≠ r) :
      arcSize c P ρ g w t ^ e * arcSize c P ρ g w r ≤
      (arcs c P ρ g w - arcSize c P ρ g w r)^e * arcSize c P ρ g w r := by
    rw [arcs,← sum_erase_eq_sub u]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (qpos q _)
      (single_le_sum (f := arcSize c P ρ g w) (fun _ _ => qpos q _)
        (mem_erase.mpr ⟨j,z⟩)) e) (qpos q _)
  rw [fee]
  split
  next h =>
    have r := mul_le_mul_of_nonneg_left (add_le_add (v b k h.2) (v k b h.2.symm))
      (joinPrice_pos e a)
    unfold joinBill incident
    linarith only [r]
  exact add_nonneg (incident_nonneg c P ρ g w e a q b) (incident_nonneg c P ρ g w e a q k)

omit [Fintype G] in
theorem fees_at (k : y ∈ P) :
    (∑ x ∈ P, fee c P ρ g w e l x y) ≤
    incident c P ρ g w e l (tip (c.perm w) P y) + incident c P ρ g w e l y := by
  have b := tip_pin (pin_live (c.perm w) k)
  rw [sum_eq_single_of_mem _ b (fun x _ n => by simp [fee,n.symm])]
  exact fee_le c P ρ g w e a q b k

end Current.Moment

end PD3
