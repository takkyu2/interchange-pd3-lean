module

public import PD3.PositiveCell

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)
/-- Freeze exactly the choices in A, retaining the other independent bits. -/
def freeze (c : Wiring S G) (A : Finset G) (w : G → Bool) : Wiring S G where
  perm v := c.perm (blend A w v)
  query := c.query
  local_change v i b z h := by
    by_cases e : i ∈ A
    · have a : blend A w (update v i b) = blend A w v := by
        funext j
        by_cases r : j = i
        · simp [r,e,blend]
        simp [blend,update_of_ne r]
      rw [a]
    have a : blend A w (update v i b) = update (blend A w v) i b := by
      funext j
      by_cases r : j = i
      · simp [r,e,blend]
      simp [blend,update_of_ne r]
    rw [a,c.local_change _ _ _ _ h]
  capacity := c.capacity

def exposed (c : Wiring S G) (U : Finset S) := U.biUnion c.asked

omit [DecidableEq S] [Fintype S] [Fintype G] in
theorem exposed_iff (U : Finset S) (k : G) :
    k ∈ exposed c U ↔ ∃ z ∈ U, c.query z = some k := by
  simp [exposed]

omit [DecidableEq S] [Fintype S] [Fintype G] in
theorem blend_agree (A : Finset G) (w v r : G → Bool) :
    blend A (blend A w v) r = blend A w r := by
  funext i
  by_cases e : i ∈ A <;> simp [blend,e]

omit [DecidableEq S] [Fintype S] [Fintype G] in
theorem freeze_agree (A : Finset G) (w v : G → Bool) :
    freeze c A (blend A w v) = freeze c A w := by
  unfold freeze
  simp only [blend_agree]

omit [DecidableEq S] [Fintype S] in
theorem fixed_row {U : Finset S} {z : S} (hz : z ∈ U) (w v : G → Bool) :
    c.perm (blend (exposed c U) w v) z = c.perm w z := by
  apply output_eq
  intro i h
  exact ite_eq_left ((exposed_iff c U i).mpr ⟨z,hz,h⟩)

def exchange (A : Finset G) (r : (G → Bool) × (G → Bool)) :=
  (blend A r.1 r.2, blend A r.2 r.1)

omit [Fintype G] in
theorem exchange_twice (A : Finset G) : Involutive (exchange A) := by
  rintro ⟨w,v⟩
  refine Prod.ext ?_ ?_ <;> funext i <;> by_cases h : i ∈ A <;> simp [exchange,blend,h]

theorem exchange_weight (A : Finset G) (w v : G → Bool) :
    (joint p).mass (blend A w v) * (joint p).mass (blend A v w) =
      (joint p).mass w * (joint p).mass v := by
  simp only [joint,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ A <;> simp [blend,h,mul_comm]

theorem blend_mean (A : Finset G) (f : (G → Bool) → ℝ) :
    (joint p).E (fun w => (joint p).E (fun v => f (blend A w v))) = (joint p).E f := by
  let F := fun r : (G → Bool) × (G → Bool) =>
    (joint p).mass r.1 * (joint p).mass r.2 * f r.1
  have e := Equiv.sum_comp (exchange_twice A).toPerm F
  change ∑ r, F (exchange A r) = ∑ r, F r at e
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simp only [F,exchange,exchange_weight] at e
  have a (w) : (∑ v, (joint p).mass w * (joint p).mass v * f w) = (joint p).mass w * f w := by
    rw [← sum_mul,← mul_sum,Law.norm,mul_one]
  simp only [a] at e
  simp only [mul_assoc,← mul_sum] at e
  exact e

omit [DecidableEq S] [Fintype S] in
theorem blend_perm (A : Finset G) (H : Wiring S G → Equiv.Perm S → ℝ) :
    (joint p).E (fun w => (joint p).E (fun v =>
      H (freeze c A w) ((freeze c A w).perm v))) =
      (joint p).E (fun w => H (freeze c A w) (c.perm w)) := by
  rw [← blend_mean p A (fun w => H (freeze c A w) (c.perm w))]
  simp only [freeze_agree]
  rfl

omit [DecidableEq S] [Fintype S] in
theorem blend_average (A : Finset G) (H : Wiring S G → (G → Bool) → ℝ)
    (e : ∀ w v, H (freeze c A w) (blend A w v) = H (freeze c A w) v) :
    (joint p).E (fun w => (joint p).E (H (freeze c A w))) =
      (joint p).E (fun w => H (freeze c A w) w) := by
  rw [← blend_mean p A (fun w => H (freeze c A w) w)]
  simp only [freeze_agree,e]

end Current

end PD3
