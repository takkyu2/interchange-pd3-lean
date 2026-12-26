module

public import PD3.PowerCycle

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

theorem refSize_pos (q : ∀ i, 0 ≤ ρ i) : 0 ≤ refSize c P ρ g w p good :=
  sum_nonneg fun i _ => mul_nonneg (q i) (mul_nonneg (ind_mem _).1
    (sum_nonneg fun _ _ => (joint p).nonneg_E fun _ => sq_nonneg _))

theorem kept_single (q : ∀ i, 0 ≤ ρ i) (f : S → S → ℝ) (a : Conserved c f) :
    2 * (joint p).E (oneCost c P (massTest c P ρ g p good e) (fun _ _ => f)) ≤
      (joint p).E (fun w => cycles c P ρ g w ^ e *
        (selected c p P good (dead (c.perm w) P) w * refEnergy c p P f w)) := by
  let J := massTest c P ρ g p good e
  let F := fun (_ : Finset S) (_ : G → Bool) => f
  have u := exposure_identity (p := p) (P := P) (g := F) (held_test c P ρ g p good e)
    (fun _ _ _ => rfl) (fun U w _ h =>
      ⟨Accept.grounded (good := good) (of_not_not fun b =>
        h (by rw [massTest,selected,ind_false b,zero_mul])),a.masked U w⟩)
  have t : 0 ≤ (joint p).E (liveCost c P J F) :=
    (joint p).nonneg_E fun w => mul_nonneg (massTest_pos c P ρ g w p good e q _)
      (sum_nonneg fun _ _ => sq_nonneg _)
  refine ((le_add_of_nonneg_left t).trans_eq u).trans_eq ?_
  apply Law.congr
  intro w
  rw [reference,massTest,reading]
  unfold refEnergy F
  ring

theorem kept_interaction (q : ∀ i, 0 ≤ ρ i) (a : ∀ i, Conserved c (g i)) :
    2 * (joint p).E (fun w => keptInteraction c P ρ g w p good e) ≤
      (joint p).E (fun w => cycles c P ρ g w ^ e * refSize c P ρ g w p good) := by
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (kept_single c P ρ g p good e q (g i) (a i)) (q i)
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · simp only [← Law.const_mul,← Law.sum]
    apply Law.congr
    intro w
    simp only [keptInteraction,cycleSize,quad,oneCost,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun C _ => by
      simp only [flow,totalFlow,row]; ring
  simp only [← Law.const_mul,← Law.sum]
  apply Law.congr
  intro w
  rw [refSize,mul_sum]
  exact sum_congr rfl fun i _ => by ring

end Current.Moment

end PD3
