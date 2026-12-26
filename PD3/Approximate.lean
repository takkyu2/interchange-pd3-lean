module

public import PD3.Simplex
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Simplex

variable {i k : ℕ}

def algebra := Algebra.adjoin ℝ (Set.range feature)

theorem dense : algebra.SeparatesPoints := by
  intro x y e
  obtain ⟨k,u⟩ := separates e
  exact ⟨feature k,⟨feature k,Algebra.subset_adjoin (Set.mem_range_self _),rfl⟩,u⟩

def mon {I : Type} [Fintype I] (d : I → ℕ) : C(Space,ℝ) := ∏ i, feature (d i)

theorem mon_apply {I : Type} [Fintype I] (d : I → ℕ) (x : Space) :
    mon d x = ∏ i, ∑' j, x.val j ^ (d i + 2) := by
  rw [mon,ContinuousMap.prod_apply]
  rfl

theorem extend_mon {I : Type} [Fintype I] (d : I → ℕ) (k : ℕ) :
    mon (fun x : Option I => x.elim k d) = feature k * mon d := by
  rw [mon,Fintype.prod_option]
  rfl

def stable (P : C(Space,ℝ) → Prop) (g : C(Space,ℝ)) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (d : I → ℕ), P (mon d * g)

/-- Closure under all mixed moments plus linearity is enough. -/
theorem approximate (P : C(Space,ℝ) → Prop)
    (c : ∀ f, P f → ∀ r : ℝ, P (r • f))
    (a : ∀ f g, P f → P g → P (f + g))
    (b : ∀ (I : Type) [Fintype I] [DecidableEq I] (d : I → ℕ), P (mon d))
    (f : C(Space,ℝ)) {ε : ℝ} (e : 0 < ε) :
    ∃ g : C(Space,ℝ), P g ∧ ‖g - f‖ < ε := by
  obtain ⟨g,t⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    algebra dense f ε e
  refine ⟨g.val,?_,t⟩
  have u (h) (v : h ∈ algebra) : ∀ q, stable P q → stable P (h*q) := by
    induction v using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k,rfl⟩ := hx
      intro q h I _ _ d
      have p := h (Option I) (fun i => i.elim k d)
      rwa [extend_mon,mul_comm (feature k),mul_assoc] at p
    | algebraMap r =>
      intro q h I _ _ d
      rw [mul_left_comm,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
      exact c _ (h I d) r
    | add f g _ _ hf hg =>
      intro q h I _ _ d
      rw [add_mul,mul_add]
      exact a _ _ (hf q h I d) (hg q h I d)
    | mul f g _ _ hf hg =>
      intro q h
      rw [mul_assoc]
      exact hf _ (hg q h)
  have w : stable P 1 := fun I _ _ d => by rw [mul_one]; exact b I d
  have y := u g.val g.property 1 w Empty (fun x => nomatch x)
  simpa [mon] using y

end Simplex

end PD3
