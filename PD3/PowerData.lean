module

public import PD3.PowerVector

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {ι : Type} [Fintype ι] (c : Wiring S G) (P : Finset S)
  (ρ : ι → ℝ) (g : ι → S → S → ℝ) (w : G → Bool)

def flow (U : Finset S) : ι → ℝ := fun i => totalFlow c (g i) U w
def closedFlow := flow c g w (dead (c.perm w) P)
def cycleSize (C : Finset S) := quad ρ (flow c g w C)
def signed := quad ρ (closedFlow c P g w)
def cycles := ∑ C ∈ internal (c.perm w) P, cycleSize c ρ g w C

def stepFlow (x : S) : ι → ℝ := fun i => arcFlow c P (g i) w x
def arcSize (x : S) := quad ρ (stepFlow c P g w x)
def arcs := ∑ x ∈ P, arcSize c P ρ g w x

def total := signed c P ρ g w + cycles c P ρ g w + arcs c P ρ g w

def diagonal (e : ℕ) :=
  (∑ C ∈ internal (c.perm w) P, cycleSize c ρ g w C ^ (e+1)) +
  (∑ x ∈ P, arcSize c P ρ g w x ^ (e+1))

variable {ρ} (q : ∀ i, 0 ≤ ρ i)
include q
omit [DecidableEq S] [Fintype G] in
theorem signed_pos : 0 ≤ signed c P ρ g w := qpos q _
omit [DecidableEq S] [Fintype G] in
theorem cycles_pos : 0 ≤ cycles c P ρ g w := sum_nonneg fun _ _ => qpos q _
omit [Fintype S] [Fintype G] in
theorem arcs_pos : 0 ≤ arcs c P ρ g w := sum_nonneg fun _ _ => qpos q _
omit [Fintype G] in
theorem total_pos : 0 ≤ total c P ρ g w :=
  add_nonneg (add_nonneg (signed_pos c P g w q) (cycles_pos c P g w q)) (arcs_pos c P g w q)

omit [Fintype G] in
theorem diagonal_pos (e : ℕ) : 0 ≤ diagonal c P ρ g w e :=
  add_nonneg (sum_nonneg fun _ _ => pow_nonneg (qpos q _) _)
    (sum_nonneg fun _ _ => pow_nonneg (qpos q _) _)

omit [DecidableEq S] [Fintype G] in
theorem cycle_le {C : Finset S} (h : C ∈ internal (c.perm w) P) :
    cycleSize c ρ g w C ≤ cycles c P ρ g w :=
  single_le_sum (f := cycleSize c ρ g w) (fun _ _ => qpos q _) h

end Current.Moment

end PD3
