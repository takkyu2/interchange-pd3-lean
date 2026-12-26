module

public import PD3.CoarseProduct

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

abbrev Kernel (I : Type) := Perm I → I → I → ℝ

def Coherent (U : Finset I) (K : Kernel I) :=
  (∀ σ i j, K σ i j = K σ j i) ∧ ∀ τ : Perm I, τ.support ≤ U →
    ∀ σ i j, K (τ * σ * τ⁻¹) (τ i) (τ j) = K σ i j

def covariance (S : Finset I) (K : Kernel I) : Fourth I :=
  fun i j a b => (shuffle S).E fun σ => K σ i j * K σ a b

def tensor (U : Finset I) (f : I → ℝ) (K : Kernel I) (σ : Perm I) :=
  ∑ i ∈ U, ∑ j ∈ U, K σ i j * (f i * f j)

def linear (U : Finset I) (f : I → ℝ) (K : Kernel I) (σ : Perm I) :=
  ∑ i ∈ U, K σ i i * f i^2

def cross (U : Finset I) (f : I → ℝ) (K : Kernel I) (σ : Perm I) :=
  ∑ i ∈ U, ∑ j ∈ U, K σ i j * pairWeight f i j

variable {K : Kernel I}

theorem conjugate (S : Finset I) (h : π.support ≤ S) (g : Perm I → ℝ) :
    (shuffle S).E (fun σ => g (π * σ * π⁻¹)) = (shuffle S).E g := by
  rw [← stable_mean S g h,← symmetric_mean S (fun σ => g (π*σ)) (σ := π⁻¹) (by rwa [Equiv.Perm.support_inv])]
  simp only [mul_assoc]

theorem Coherent.sym (d : Coherent U K) (h : U ⊆ S) : Sym U (covariance S K) := by
  refine ⟨fun i j a b => Law.congr _ fun σ => by rw [d.1 σ i j],
    fun i j a b => Law.congr _ fun σ => by rw [d.1 σ a b],?_⟩
  intro τ e i j a b
  unfold covariance
  rw [← conjugate S (e.trans h) (fun σ => K σ (τ i) (τ j) * K σ (τ a) (τ b))]
  simp only [d.2 τ e]

theorem off_eval (S U : Finset I) (K : Kernel I) (f : I → ℝ) :
    (shuffle S).E (fun σ => cross U f K σ ^ 2) = product U (covariance S K) (pairWeight f) := by
  simp only [cross,pow_two,sum_mul,mul_sum,Law.sum,product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [covariance,← Law.mul_const,← Law.mul_const]
  exact Law.congr _ fun σ => by ring

def Cap (S U : Finset I) (K : Kernel I) (p q : ℝ) :=
  OffBound U (covariance S K) p ∧
    ∀ i ∈ U, ∀ j ∈ U, covariance S K i i j j ≤ p + q*ind (i=j)

theorem linear_bound (g : Cap S U K p q) (f : I → ℝ) :
    (shuffle S).E (fun σ => linear U f K σ ^ 2) ≤ p * Z U f^2 + q * quartic U f := by
  have h : (shuffle S).E (fun σ => linear U f K σ ^ 2) =
      ∑ i ∈ U, ∑ j ∈ U, covariance S K i i j j * (f i ^ 2 * f j ^ 2) := by
    simp only [linear,pow_two,sum_mul,mul_sum,Law.sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [covariance,← Law.mul_const]
    exact Law.congr _ fun σ => by ring
  rw [h,← show T U (fun i => f i ^ 2) = Z U f from rfl,
    ← show Z U (fun i => f i ^ 2) = quartic U f from by simp only [Z,quartic,← pow_mul],
    ← quad_sum]
  exact sum_le_sum fun _ a => sum_le_sum fun _ b =>
    mul_le_mul_of_nonneg_right (g.2 _ a _ b) (by positivity)

omit [Fintype I] in
theorem tensor_split (U : Finset I) (f : I → ℝ) (K : Kernel I) (σ : Perm I) :
    tensor U f K σ = linear U f K σ + cross U f K σ := by
  rw [linear,cross,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← add_sum_erase _ _ hi,← add_sum_erase U _ hi]
  simp only [pairWeight,ite_true,mul_zero,zero_add,pow_two]
  exact congrArg (_ + ·) (sum_congr rfl fun j hj =>
    by rw [ite_eq_right (Ne.symm (mem_erase.mp hj).1)])

theorem Coherent.bound (d : Coherent U K) (a : U ⊆ S) (h : 0 ≤ p) (g : Cap S U K p q)
    (f : I → ℝ) :
    (shuffle S).E (fun σ => tensor U f K σ ^ 2) ≤
    52*p*sizeSq U f^2 + 2*q*quartic U f := by
  have j := product_bound (d.sym a) h g.1 f
  rw [← off_eval] at j
  have b (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by linarith only [sq_nonneg (x-y)]
  simp only [tensor_split]
  refine (Law.mono _ fun _ => b ..).trans ?_
  rw [Law.const_mul,Law.add]
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Z_nn U f)
    (le_add_of_nonneg_right (sq_nonneg (T U f))) 2) h
  unfold sizeSq at *
  linarith only [linear_bound g f,j,c]

end Coarse
end Marks

end PD3
