module

public import PD3.MixtureLimit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {S : Finset I} {ρ : Equiv.Perm I} {b c : I → R3} {u : ℝ}

open Stein Real
variable {x : (Fin k → ℝ) → ℝ} {δ : ℝ}

variable {μ ν a : ℝ} {p q : Fin k → ℝ}
variable {M : ℝ} {G H : Fin k → Fin k → ℝ} {α : Fin k → ℝ} {β : ℝ}

def centered (p z : Fin k → ℝ) := ∑ i, p i * z i ^ 2 - (∑ i, p i * z i)^2

theorem center_form (p z : Fin k → ℝ) :
    bridgeQuad p (fun i j => z i * z j) = centered p z := by
  unfold bridgeQuad centered
  simp only [sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,pow_two]
  rw [sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem center_positive (x : ∀ i, 0 ≤ p i) (y : ∑ i, p i ≤ 1) (z : Fin k → ℝ) :
    0 ≤ centered p z := by
  let m := ∑ i, p i * z i
  have a : 0 ≤ ∑ i, p i * (z i-m)^2 :=
    sum_nonneg fun i _ => mul_nonneg (x i) (sq_nonneg _)
  have e (i : Fin k) : p i * (z i-m)^2 =
      p i * z i^2 - p i * z i * (2*m) + p i * m^2 := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← sum_mul] at a
  change 0 ≤ (∑ i, p i * z i ^ 2) - m * (2*m) + (∑ i, p i)*m^2 at a
  change 0 ≤ (∑ i, p i * z i ^ 2) - m^2
  linarith only [a,mul_le_mul_of_nonneg_right y (sq_nonneg m)]

omit [DecidableEq I] [Fintype I] in
theorem scatter_form (p : Fin k → ℝ) (S : Finset I) (w : Fin k → I → ℝ) :
    bridgeQuad p (matrix S w) = ∑ l ∈ S, centered p (fun i => w i l) := by
  simp only [← center_form,bridgeQuad,matrix,mul_sum]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun _ _ => sum_comm

omit [DecidableEq I] [Fintype I] in
theorem scatter_positive (μ : ℝ) (x : ∀ i, 0 ≤ p i)
    (S : Finset I) (w : Fin k → I → ℝ) :
    0 ≤ bridgeQuad (profile μ p) (matrix S w) := by
  rw [scatter_form]
  obtain ⟨a,b⟩ := profile_norm μ x
  exact sum_nonneg fun _ _ => center_positive a b _

omit [DecidableEq I] [Fintype I] in
theorem signal_exact (μ : ℝ) (x : ∀ i, 0 ≤ p i) (S : Finset I)
    (w : Fin k → I → ℝ) (α : Fin k → ℝ) (β : ℝ) :
    signal μ (matrix S w) α β p =
      exp (-bridgeQuad (profile μ p) (matrix S w)/2) * cos (phase α β p) := by
  rw [signal,damp,max_eq_left (scatter_positive μ x S w)]

def isotropic (K : ℝ) (ζ : Fin k → R3) (i j : Fin k) := K * scalar (ζ i) (ζ j)

theorem isotropic_positive {K : ℝ} (hK : 0 ≤ K)
    (x : ∀ i, 0 ≤ p i) (y : ∑ i, p i ≤ 1) (ζ : Fin k → R3) :
    0 ≤ bridgeQuad p (isotropic K ζ) := by
  have e : bridgeQuad p (isotropic K ζ) = K * bridgeQuad p (matrix univ ζ) := by
    simp only [bridgeQuad,isotropic,scalar,matrix,mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    exact sum_congr rfl fun _ _ => by ring
  rw [e,scatter_form]
  exact mul_nonneg hK (sum_nonneg fun _ _ => center_positive x y _)

end Blocks

end PD3
