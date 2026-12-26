module

public import PD3.ArcMass

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (good : (G → Bool) → Prop)

variable (g : S → S → ℝ) (w : G → Bool)

def dropped :=
  5 * lost c p P good g w ^ 2 +
    (1-selected c p P good (dead (c.perm w) P) w) * arcSum (c.perm w) P g

def kept := selected c p P good (dead (c.perm w) P) w * rateCost c p P g w

theorem lost_mass : lost c p P good g w ≤ ∑ z, |row c g w z| :=
  lost_le c p P good g w _ (fun _ => abs_nonneg _) (fun _ _ _ => abs_sum_le_sum_abs ..)

theorem dropped_mass :
    dropped c p P good g w ≤ 6 * (∑ z, |row c g w z|)^2 := by
  have a := pow_le_pow_left₀ (lost_nonneg c p P good g w) (lost_mass c p P good g w) 2
  have b : (1-selected c p P good (dead (c.perm w) P) w) * arcSum (c.perm w) P g ≤
      (∑ z, |row c g w z|)^2 :=
    (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
      (sub_le_self _ (ind_mem _).1)).trans (arcs_le_mass _ _ _)
  unfold dropped
  linarith only [a,b]

theorem dropped_accept (b : 0 < (joint p).mass w) (a : good w) :
    dropped c p P good g w = 5 * lost c p P good g w ^ 2 := by
  simp only [dropped,selected,ind_true (accept_self b a),sub_self,zero_mul,add_zero]

theorem kept_eq {v : G → Bool} (b : SameCell c P v w) (pos : 0 < (joint p).mass v)
    (e : good v) : kept c p P good g w = rateCost c p P g v := by
  have a : Accept c p P good (dead (c.perm w) P) w := ⟨v,pos,e,b⟩
  rw [kept,selected,ind_true a,one_mul,rateCost,rateCost,b.energy g p,b.trace g p]

theorem restore_estimate (a : Conserved c g) :
    (joint p).E (measured c P g) ≤ (joint p).E (kept c p P good g) +
      (joint p).E (dropped c p P good g) := by
  rw [← Law.add]
  apply (selected_estimate p P good a).trans
  exact ((joint p).congr fun w => add_assoc _ _ _).le

end Current

end PD3
