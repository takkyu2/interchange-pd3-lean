module

public import PD3.PowerSup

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
variable (n : ℕ)

def groups (P : Finset S) (e : ℕ) := P.powerset.filter (fun A => A.card ≤ e)

omit [DecidableEq S] [Fintype S] in
theorem groups_ne : (groups P e).Nonempty :=
  ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩⟩

def ceiling := (groups P e).sup' (groups_ne P e) (conditional c P ρ g w p)

def need := traceError c P ρ g w p good + refSize c P ρ g w p good + ceiling c P ρ g w p e

/-- What remains to be paid after absorbing one copy of the actual
total. Defined on the actual flags, pins and gate answers. -/
def demand := max 0 (tolerance e n * need c P ρ g w p good e - total c P ρ g w)

def billMoment := total c P ρ g w ^ e * need c P ρ g w p good e

theorem ceiling_ge (A : Finset S) (k : A ⊆ P) (b : A.card ≤ e) :
    conditional c P ρ g w p A ≤ ceiling c P ρ g w p e :=
  le_sup' _ (mem_filter.mpr ⟨mem_powerset.mpr k,b⟩)

theorem ceiling_le {M : ℝ}
    (h : ∀ A ⊆ P, A.card ≤ e → conditional c P ρ g w p A ≤ M) :
    ceiling c P ρ g w p e ≤ M :=
  sup'_le _ _ fun _ a => h _ (mem_powerset.mp (mem_filter.mp a).1) (mem_filter.mp a).2

theorem ceiling_pos (q : ∀ i, 0 ≤ ρ i) : 0 ≤ ceiling c P ρ g w p e := by
  refine le_trans ?_ (ceiling_ge c P ρ g w p e ∅ (empty_subset _) (by simp))
  exact div_nonneg ((joint p).nonneg_E fun _ => mul_nonneg (ind_mem _).1
    (sum_nonneg fun _ _ => qpos q _)) (Law.prob_mem ..).1

theorem demand_pos : 0 ≤ demand c P ρ g w p good e n := le_max_left ..

end Current.Moment

end PD3
