module

public import PD3.TargetMeas

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

variable {u : Sticks} {K : ℝ}

theorem marginal_sum (h : HasSum (pd u) 1) :
    HasSum (marginal (pd u)) (1-powerMass 2 u) :=
  h.sub (pd_power u (by decide))

def rowEnergy (u : Sticks) (i : ℕ) :=
  pd u i ^ 2 * (1+powerMass 2 u) - 2 * pd u i ^ 3

theorem row_sum (u : Sticks) (i : ℕ) :
    HasSum (fun j => endKernel (pd u) i j ^ 2) (rowEnergy u i) := by
  have e := (hasSum_ite_eq' i (pd u i ^ 2-2*pd u i ^ 3)).add
    ((pd_power u (by decide : 0 < 2)).mul_left (pd u i ^ 2))
  unfold rowEnergy
  rw [show pd u i ^ 2 * (1 + powerMass 2 u) - 2 * pd u i ^ 3 =
    (pd u i ^ 2-2*pd u i ^ 3) + pd u i ^ 2 * powerMass 2 u by ring]
  apply e.congr_fun
  intro j
  by_cases hij : i = j
  · subst j
    simp only [endKernel,ite_true]
    ring
  simp only [endKernel,ite_eq_right hij]
  ring

theorem rows_sum (u : Sticks) :
    HasSum (rowEnergy u) (powerMass 2 u * (1+powerMass 2 u) - 2*powerMass 3 u) :=
  ((pd_power u (by decide : 0 < 2)).mul_right _).sub ((pd_power u (by decide : 0 < 3)).mul_left _)

theorem wSq_int (K : ℝ) (u : Sticks) (i : ℕ) :
    Integrable (fun w => wSq K (u,w) i) wiener :=
  gauss_int_pow (coordinate_gaussian K (pd_nonneg u) i 1 0) (by decide)

theorem wSq_mean (hK : 0 ≤ K) (h : HasSum (pd u) 1) (i : ℕ) :
    (∫ w, wSq K (u,w) i ∂wiener) = K*marginal (pd u) i :=
  (centered_two (coordinate_gaussian K (pd_nonneg u) i 1 0)
    (coordinate_mean K (pd_nonneg u) i 1 0)).trans (end_var hK (pd_nonneg u) h i)

theorem conditional_first (hK : 0 ≤ K) (h : HasSum (pd u) 1) :
    (∀ᵐ w ∂wiener, Summable (wSq K (u,w))) ∧
    Integrable (fun w => phiInf K (u,w)) wiener ∧
    (∫ w, phiInf K (u,w) ∂wiener) = K*(1-powerMass 2 u) := by
  have e : HasSum (fun i => ∫ w, wSq K (u,w) i ∂wiener) (K*(1-powerMass 2 u)) :=
    ((marginal_sum h).mul_left _).congr_fun (wSq_mean hK h)
  obtain ⟨a,b,c⟩ := positive_sum (wSq_int K u) (fun i w => wSq_nonneg ..) e.summable
  exact ⟨a,b,c.unique e⟩

theorem wSq_pair (hK : 0 ≤ K) (h : HasSum (pd u) 1) (i j : ℕ) :
    Integrable (fun w => wSq K (u,w) i * wSq K (u,w) j) wiener ∧
    (∫ w, wSq K (u,w) i * wSq K (u,w) j ∂wiener) =
      K^2 * (marginal (pd u) i * marginal (pd u) j + 2 * endKernel (pd u) i j ^ 2) := by
  obtain ⟨a,b⟩ := gaussian_mixed (joint_pair_gaussian K (pd_nonneg u) i j 1 1 0 0)
    (coordinate_mean K (pd_nonneg u) ..) (coordinate_mean K (pd_nonneg u) ..)
  refine ⟨a,b.trans ?_⟩
  rw [end_var hK (pd_nonneg u) h, end_var hK (pd_nonneg u) h,end_cov hK (pd_nonneg u) h]
  ring

theorem cross_sum (hK : 0 ≤ K) (h : HasSum (pd u) 1) (i : ℕ) :
    Integrable (fun w => wSq K (u,w) i * phiInf K (u,w)) wiener ∧
    (∫ w, wSq K (u,w) i * phiInf K (u,w) ∂wiener) =
      K^2 * (marginal (pd u) i * (1 - powerMass 2 u) + 2 * rowEnergy u i) := by
  have e := ((((marginal_sum h).mul_left (marginal (pd u) i)).add
    ((row_sum u i).mul_left 2)).mul_left (K^2)).congr_fun
    (g := fun j => ∫ w, wSq K (u,w) i * wSq K (u,w) j ∂wiener)
    (fun j => (wSq_pair hK h i j).2)
  obtain ⟨_,b,c⟩ := positive_sum (fun j => (wSq_pair hK h i j).1)
    (fun j w => mul_nonneg (wSq_nonneg ..) (wSq_nonneg ..)) e.summable
  simp_rw [tsum_mul_left] at b c
  exact ⟨b,c.unique e⟩

theorem conditional_second (hK : 0 ≤ K) (h : HasSum (pd u) 1) :
    Integrable (fun w => phiInf K (u,w) ^ 2) wiener ∧
    (∫ w, phiInf K (u,w) ^ 2 ∂wiener) =
      K^2 * (1 - 4*powerMass 3 u + 3*(powerMass 2 u)^2) := by
  have e := ((((marginal_sum h).mul_right (1-powerMass 2 u)).add
    ((rows_sum u).mul_left 2)).mul_left (K^2)).congr_fun
    (g := fun i => ∫ w, wSq K (u,w) i * phiInf K (u,w) ∂wiener)
    (fun i => (cross_sum hK h i).2)
  obtain ⟨_,b,c⟩ := positive_sum (fun i => (cross_sum hK h i).1)
    (fun i w => mul_nonneg (wSq_nonneg ..) (phiInf_nonneg ..)) e.summable
  simp_rw [tsum_mul_right] at b c
  simp_rw [sq]
  exact ⟨b,(c.unique e).trans (by ring)⟩

end PD3
