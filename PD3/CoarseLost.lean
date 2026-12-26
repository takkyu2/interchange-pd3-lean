module

public import PD3.CoarseOdds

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

def lost (B : Finset I) : Kernel I :=
  fun σ i j => ind (arrival σ B i = none) * ind (arrival σ B j = none)

def remain (S B : Finset I) (f : I → ℝ) (σ : Perm I) :=
  ∑ i ∈ S \ B, ind (arrival σ B i = none) * f i

theorem lost_stable (S B : Finset I) : Coherent (S \ B) (lost B) :=
  ⟨fun _ _ _ => mul_comm ..,fun τ h _ _ _ => by simp only [lost,stable_arrival h]⟩

omit [Fintype I] in
theorem lost_diag (B : Finset I) (σ : Perm I) (i : I) :
    lost B σ i i = ind (arrival σ B i = none) := by
  rw [lost,← ind_and,and_self]

omit [Fintype I] in
theorem lost_sq (S B : Finset I) (f : I → ℝ) (σ : Perm I) :
    remain S B f σ ^ 2 = tensor (S \ B) f (lost B) σ := by
  simp only [remain,tensor,pow_two,sum_mul,mul_sum,lost]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem lost_cap (h : B ⊆ S) : Cap S (S \ B) (lost B)
    (2/((B.card:ℝ)+1)^2) (1/((B.card:ℝ)+1)) := by
  constructor
  · intro i u j v a _ b _ d _
    unfold covariance lost
    rw [abs_of_nonneg (Law.nonneg_E _ fun _ =>
      mul_nonneg (mul_nonneg (ind_mem _).1 (ind_mem _).1)
        (mul_nonneg (ind_mem _).1 (ind_mem _).1))]
    refine le_trans (Law.mono _ fun _ => ?_) (missed_pair h u v d)
    rw [← ind_and,← ind_and]
    exact mul_le_of_le_one_right (ind_mem _).1 (ind_mem _).2
  intro i u j v
  simp only [covariance,lost_diag]
  by_cases d : i = j
  · subst j
    obtain ⟨l,r⟩ := mem_sdiff.mp u
    simp only [← ind_and,and_self]
    rw [ind_true trivial,mul_one]
    exact le_trans (missing h l r).le (le_add_of_nonneg_left (by positivity))
  rw [ind_false d,mul_zero,add_zero]
  exact missed_pair h u v d

theorem fourth_remain (h : B ⊆ S) (f : I → ℝ) :
    (shuffle S).E (fun σ => remain S B f σ ^ 4) ≤
    104/((B.card:ℝ)+1)^2*sizeSq (S \ B) f^2 + 2/((B.card:ℝ)+1)*quartic (S \ B) f := by
  simp only [show (4:ℕ) = 2*2 from rfl,pow_mul,lost_sq]
  refine (Coherent.bound (lost_stable S B) sdiff_subset (by positivity) (lost_cap h) f).trans_eq ?_
  ring

theorem second_remain (h : B ⊆ S) (f : I → ℝ) :
    |(shuffle S).E (fun σ => remain S B f σ ^ 2) - Z (S \ B) f/((B.card:ℝ)+1)| ≤
    2/((B.card:ℝ)+1)^2 * sizeSq (S \ B) f := by
  let U := S \ B
  obtain ⟨c,p,w⟩ := ((lost_stable S B).sym sdiff_subset).two (by positivity) (lost_cap h).1
  have l : (shuffle S).E (fun σ => linear U f (lost B) σ) = Z U f/((B.card:ℝ)+1) := by
    simp only [linear,lost_diag,Law.sum,Law.mul_const,Z,sum_div]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    change (shuffle S).prob (fun σ => arrival σ B i = none) * _ = _
    rw [missing h u v]
    ring
  have t : (shuffle S).E (fun σ => cross U f (lost B) σ) = c * (T U f^2 - Z U f) := by
    rw [← total_weight]
    simp only [cross,Law.sum,Law.mul_const,sideSum,mul_sum]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    by_cases e : i = j
    · simp [pairWeight,e]
    rw [← w i hi j hj e,covariance]
    simp only [lost,← ind_and,and_self]
  simp only [lost_sq,tensor_split,Law.add]
  rw [l,t,add_sub_cancel_left,abs_mul]
  refine mul_le_mul p ?_ (abs_nonneg _) (by positivity)
  unfold sizeSq
  exact abs_sub_le_iff.mpr ⟨by linarith only [Z_nn U f], by linarith only [sq_nonneg (T U f)]⟩

end Coarse
end Marks

end PD3
