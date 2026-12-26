module

public import PD3.PowerClosed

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

def totalMean (U : Finset S) :=
  μ.E fun o => (joint (p o)).E fun w => total c (P o ∪ U) ρ g w ^ (e+1)

def diagMean (U : Finset S) :=
  μ.E fun o => (joint (p o)).E fun w => diagonal c (P o ∪ U) ρ g w e

def errorMean (U : Finset S) :=
  μ.E fun o => (joint (p o)).E fun w => billMoment c (P o ∪ U) ρ g w (p o) (good o U) e

def demandMean (n : ℕ) (U : Finset S) :=
  μ.E fun o => (joint (p o)).E fun w => demand c (P o ∪ U) ρ g w (p o) (good o U) e n ^ (e+1)

theorem demandMean_nn (n : ℕ) (U : Finset S) :
    0 ≤ demandMean c ρ g μ P p good e n U :=
  μ.nonneg_E fun o => (joint (p o)).nonneg_E fun w =>
    pow_nonneg (demand_pos c (P o ∪ U) ρ g w (p o) (good o U) e n) _

variable {ρ} (q : ∀ i, 0 ≤ ρ i) (a : ∀ i, Conserved c (g i))
include q

theorem mean_tolerance (n : ℕ) (U : Finset S) :
    tolerance e n * errorMean c ρ g μ P p good e U ≤
      demandMean c ρ g μ P p good e n U + 2 * totalMean c ρ g μ P p e U := by
  unfold errorMean totalMean demandMean
  simp only [← Law.const_mul,← Law.add]
  exact μ.mono fun o => (joint (p o)).mono fun w =>
    billMoment_le c (P o ∪ U) g w (p o) (good o U) e n q

include a

theorem mean_le (U : Finset S) :
    totalMean c ρ g μ P p e U ≤ master e *
      (diagMean c ρ g μ P p e U + errorMean c ρ g μ P p good e U) := by
  unfold totalMean diagMean errorMean
  rw [← μ.add,← μ.const_mul]
  exact μ.mono fun o => completed c (P o ∪ U) g (p o) (good o U) e q a

theorem mean_delete {l : ℝ} (h : 0 ≤ l) (U A : Finset S) (s : A ⊆ U) :
    (∑ x ∈ A, l * (diagMean c ρ g μ P p e (U.erase x) - diagMean c ρ g μ P p e U)) ≤
      2 * (diagMean c ρ g μ P p e U + joinPrice e l * errorMean c ρ g μ P p good e U) := by
  have f := μ.mono fun o => remove_mean c (P o) g (p o) (good o U) e q a h U A s
  simp only [μ.sum,μ.const_mul,μ.add,μ.sub] at f
  exact f

theorem over_pins (B : Finset S) {K : ℝ}
    (k : ∀ U ⊆ B, demandMean c ρ g μ P p good e B.card U ≤ K)
    {R : Finset S} (s : R ⊆ B) :
    totalMean c ρ g μ P p e R ≤ 2*master e*diagMean c ρ g μ P p e B + K := by
  have z := (demandMean_nn c ρ g μ P p good e B.card B).trans (k B subset_rfl)
  refine maximum B _ _ (errorMean c ρ g μ P p good e) e z ?_ ?_ ?_
    (fun U _ => mean_le c g μ P p good e q a U)
    (fun U _ => mean_delete c g μ P p good e q a (scale_pos e B.card).le U) s
  · exact fun U _ => μ.nonneg_E fun o => (joint (p o)).nonneg_E fun w =>
      pow_nonneg (total_pos c (P o ∪ U) g w q) _
  · exact fun U _ => μ.mono fun o => (joint (p o)).mono fun w =>
      diagonal_total c (P o ∪ U) g w e q
  exact fun U h => (mean_tolerance c g μ P p good e q B.card U).trans
    (add_le_add (k U h) le_rfl)

end Current.Moment

end PD3
