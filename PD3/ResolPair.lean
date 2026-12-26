module

public import PD3.ResolRange
public import PD3.FlagLaw

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3



open Toth34 Toth34.Readers Toth34.Route
namespace Current
namespace Resol
open Damped
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {P A : Finset S} {x y z : S} {r t a b : ℝ}

abbrev Environment (I : Type) := (I → Bool) × (I → Bool)

variable {I : Type} [Fintype I] [DecidableEq I] (q low : ℝ)

/-- The joint law of the candidate bits and the actual gate outcomes. -/
def ensemble (I : Type) [Fintype I] [DecidableEq I] (q low : ℝ) : Law (Environment I) where
  mass z := (Flags.marks I q low).mass z.1 * (joint (Flags.rates low z.1)).mass z.2
  nonneg _ := mul_nonneg (Law.nonneg ..) (Law.nonneg ..)
  norm := by rw [Fintype.sum_prod_type]; simp [← mul_sum,Law.norm]

theorem ensemble_E (f : Environment I → ℝ) :
    (ensemble I q low).E f =
      (Flags.marks I q low).E fun h => (joint (Flags.rates low h)).E fun w => f (h,w) := by
  simp only [Law.E,ensemble,Fintype.sum_prod_type,mul_assoc,mul_sum]

def patch (A : Finset I) (x y : Environment I) : Environment I :=
  (blend A x.1 y.1,blend A x.2 y.2)

def switch (A : Finset I) (r : Environment I × Environment I) :=
  (patch A r.1 r.2, patch A r.2 r.1)

omit [Fintype I] in
theorem switch_involutive (A : Finset I) : Involutive (switch A) := by
  rintro ⟨⟨h,w⟩,⟨h',w'⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext i <;>
    by_cases e : i ∈ A <;> simp [switch,patch,blend,e]

theorem patch_weight (A : Finset I) (x y : Environment I) :
    (ensemble I q low).mass (patch A x y) * (ensemble I q low).mass (patch A y x) =
      (ensemble I q low).mass x * (ensemble I q low).mass y := by
  simp only [ensemble,patch,Flags.marks,joint,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases e : i ∈ A <;> simp [Flags.rates,blend,e,mul_comm]

theorem patch_preserves (A : Finset I) : Preserves (ensemble I q low) (patch A) := by
  intro f
  let μ := ensemble I q low
  let F : Environment I × Environment I → ℝ := fun r =>
    μ.mass r.1 * μ.mass r.2 * f r.1
  have e := Equiv.sum_comp (switch_involutive A).toPerm F
  change ∑ r, F (switch A r) = ∑ r, F r at e
  rw [Fintype.sum_prod_type] at e
  conv_rhs at e => rw [Fintype.sum_prod_type]
  simp only [F,switch,μ,patch_weight] at e
  have a (w) : (∑ v, μ.mass w * μ.mass v * f w) = μ.mass w * f w := by
    rw [← sum_mul,← mul_sum,Law.norm,mul_one]
  unfold μ at a
  simp only [a] at e
  simp only [mul_assoc,← mul_sum] at e
  exact e


theorem ensemble_pos {o : Environment I} :
    0 < (ensemble I q low).mass o ↔
    0 < (Flags.marks I q low).mass o.1 ∧ 0 < (joint (Flags.rates low o.1)).mass o.2 :=
  by
    constructor
    · intro t
      exact (mul_pos_iff.mp t).resolve_right fun s => (Law.nonneg ..).not_gt s.1
    exact fun h => mul_pos h.1 h.2

theorem ensemble_marks (f : (I → Bool) → ℝ) :
    (ensemble I q low).E (fun u => f u.1) = (Flags.marks I q low).E f := by
  rw [ensemble_E]
  simp only [Law.const]

theorem ensemble_actual (a : 0 ≤ q) (b : q ≤ low) (c : 0 < low) (d : low ≤ 1)
    (p : I → Law Bool) (e : ∀ i, (p i).mass true = q) (f : (I → Bool) → ℝ) :
    (ensemble I q low).E (fun u => f u.2) = (joint p).E f := by
  rw [ensemble_E]
  exact Flags.combine a b c d p e f


end Resol
end Current

end PD3
