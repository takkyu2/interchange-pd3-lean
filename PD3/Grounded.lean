module

public import PD3.Potential
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)
/-- Every component of the positive-probability transitions meets a pin.
Zero-mass configurations, including frozen gates, are irrelevant here. -/
def Grounded (c : Wiring S G) (p : G → Law Bool) (P : Finset S) :=
  ∀ U : Finset S, Disjoint P U → (∀ w, 0 < (joint p).mass w → Closed (c.perm w) U) → U = ∅

def transition (c : Wiring S G) (p : G → Law Bool) (u : S → ℝ) (z : S) :=
  (joint p).E (fun w => u (c.perm w z))

def operator (c : Wiring S G) (p : G → Law Bool) (P : Finset S) : (S → ℝ) →ₗ[ℝ] S → ℝ where
  toFun u z := if z ∈ P then u z else u z - transition c p u z
  map_add' u v := by
    funext z
    simp only [Pi.add_apply,transition,Law.add]
    split <;> ring
  map_smul' t u := by
    funext z
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,transition,Law.const_mul]
    split <;> ring

omit [DecidableEq S] in
theorem doubly (u : S → ℝ) : ∑ z, transition c p u z = ∑ z, u z := by
  rw [show (∑ z, transition c p u z) = (joint p).E (fun w => ∑ z, u (c.perm w z))
    from (Law.sum _ _ (fun z w => u (c.perm w z))).symm]
  simp only [Equiv.sum_comp,Law.const]

def dissipation (c : Wiring S G) (p : G → Law Bool) (u : S → ℝ) :=
  ∑ z, (joint p).E (fun w => (u (c.perm w z)-u z)^2)

omit [DecidableEq S] in
theorem dissipation_eq (u : S → ℝ) :
    dissipation c p u = 2 * ∑ z, u z * (u z - transition c p u z) := by
  have h (z) : (joint p).E (fun w => (u (c.perm w z)-u z)^2) =
      transition c p (fun y => u y ^ 2) z + u z^2 - 2*(u z * transition c p u z) := by
    simp only [transition,sub_sq,Law.add,Law.sub,Law.const,Law.mul_const,Law.const_mul]
    ring
  rw [dissipation,sum_congr rfl (fun z _ => h z)]
  simp only [sum_sub_distrib,sum_add_distrib,doubly,mul_sub,← mul_sum,sq]
  ring

variable {c p} {P : Finset S}

omit [DecidableEq S] in
theorem dissipation_zero {u : S → ℝ} (a : dissipation c p u = 0)
    {w : G → Bool} (b : 0 < (joint p).mass w) (z : S) :
    u (c.perm w z) = u z := by
  have e := (sum_eq_zero_iff_of_nonneg (fun (z : S) (_ : z ∈ univ) =>
    (joint p).nonneg_E (fun w => sq_nonneg (u (c.perm w z)-u z)))).mp a z (mem_univ _)
  have d := (sum_eq_zero_iff_of_nonneg (fun (v : G → Bool) (_ : v ∈ univ) =>
    mul_nonneg ((joint p).nonneg v) (sq_nonneg (u (c.perm v z)-u z)))).mp e w (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp d).resolve_left b.ne'))

theorem Grounded.injective (h : Grounded c p P) : Injective (operator c p P) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro u hu
  have a (z) : (if z ∈ P then u z else u z - transition c p u z) = 0 := congrFun hu z
  have b (z) : u z * (u z - transition c p u z) = 0 := by
    have e := a z
    split at e
    · rw [e,zero_mul]
    rw [e,mul_zero]
  have d : dissipation c p u = 0 := by rw [dissipation_eq]; simp [b]
  let U := univ.filter fun z => u z ≠ 0
  have e : U = ∅ := by
    apply h
    · refine disjoint_left.mpr fun z hz hy => (mem_filter.mp hy).2 ?_
      simpa [hz] using a z
    intro w hw z
    simp only [U,mem_filter,mem_univ,dissipation_zero d hw z]
  funext z
  by_contra n
  have o : z ∈ U := mem_filter.mpr ⟨mem_univ _,n⟩
  rw [e] at o
  exact notMem_empty z o

theorem Grounded.solve (h : Grounded c p P) (a : S → ℝ) :
    ∃! u, operator c p P u = a := by
  obtain ⟨u,r⟩ := (LinearMap.injective_iff_surjective.mp h.injective) a
  exact ⟨u,r,fun _ t => h.injective (t.trans r.symm)⟩

omit [DecidableEq S] in
theorem Grounded.of_clear {w : G → Bool} (b : 0 < (joint p).mass w) (e : Clear (c.perm w) P) :
    Grounded c p P :=
  fun _ d h => e.no_closed (h w b) d

end Current

end PD3
