module

public import PD3.PowerInside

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

def readCycles (U : Finset S) (v : G → Bool) :=
  ∑ C ∈ inside (c.perm v) U, cycleSize c ρ g v C

def massTest (U : Finset S) (v : G → Bool) :=
  selected c p P good U v * (readCycles c ρ g U v)^e

omit [Fintype G] [DecidableEq S] in
theorem reading : readCycles c ρ g (dead (c.perm w) P) w = cycles c P ρ g w := rfl

omit [Fintype G] in
theorem reading_except {C : Finset S} (h : C ∈ internal (c.perm w) P) :
    readCycles c ρ g (dead (c.perm w) P \ C) w = cycles c P ρ g w - cycleSize c ρ g w C := by
  rw [readCycles,inside_removed h,eq_sub_iff_add_eq]
  exact sum_erase_add _ _ h

omit [Fintype S] [DecidableEq S] in
theorem held_cycles (U : Finset S) : within (exposed c U) (readCycles c ρ g U) := by
  intro w v
  have a (z) (h : z ∈ U) : c.perm (blend (exposed c U) w v) z = c.perm w z :=
    fixed_row c h w v
  rw [readCycles,readCycles,inside_eq a]
  refine sum_congr rfl fun C k => congrArg (quad ρ) ?_
  have d := mem_powerset.mp (mem_filter.mp k).1
  exact funext fun i => sum_congr rfl fun z hz => congrArg (g i z) (a _ (d hz))

omit [DecidableEq S] in
theorem held_test (U : Finset S) : within (exposed c U) (massTest c P ρ g p good e U) := by
  intro w v
  rw [massTest,selected_within c p P good U w v,held_cycles c ρ g U w v]
  rfl

omit [DecidableEq S] in
theorem massTest_pos (q : ∀ i, 0 ≤ ρ i) (U : Finset S) :
    0 ≤ massTest c P ρ g p good e U w :=
  mul_nonneg (ind_mem _).1 (pow_nonneg (sum_nonneg fun _ _ => qpos q _) _)

def refSize := ∑ i, ρ i * (selected c p P good (dead (c.perm w) P) w *
  refEnergy c p P (g i) w)

def cycleInteraction := ∑ C ∈ internal (c.perm w) P,
  (cycles c P ρ g w - cycleSize c ρ g w C)^e * cycleSize c ρ g w C

def keptInteraction := ∑ C ∈ internal (c.perm w) P,
  massTest c P ρ g p good e (dead (c.perm w) P \ C) w * cycleSize c ρ g w C

end Current.Moment

end PD3
