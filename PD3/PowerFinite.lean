module

public import PD3.PowerMixture

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {ι : Type} [Fintype ι] {Ω : Type} [Fintype Ω]
  (c : Wiring S G) (ρ : ι → ℝ) (g : ι → S → S → ℝ)
  (μ : Law Ω) (P : Ω → Finset S) (p : Ω → G → Law Bool)
  (good : Ω → Finset S → (G → Bool) → Prop) (e : ℕ)

def worst (B : Finset S) :=
  B.powerset.sup' ⟨B,mem_powerset.mpr subset_rfl⟩
    (demandMean c ρ g μ P p good e B.card)

/-- Uniform finite estimate for all additional pin patterns inside B.
No upper bound on the corrections or on the clock history is assumed. -/
theorem finite_moment (B : Finset S) (q : ∀ i, 0 ≤ ρ i) (a : ∀ i, Conserved c (g i))
    {R : Finset S} (s : R ⊆ B) :
    totalMean c ρ g μ P p e R ≤
      2*master e*diagMean c ρ g μ P p e B + worst c ρ g μ P p good e B :=
  over_pins c g μ P p good e q a B
    (fun _ h => le_sup' _ (mem_powerset.mpr h)) s

end Current.Moment

end PD3
