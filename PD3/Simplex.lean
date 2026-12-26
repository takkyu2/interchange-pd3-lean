module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Simplex

variable {i k : ℕ}

/-- Product topology allows missing mass in microscopic cycles. -/
def domain : Set (ℕ → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ Antitone x ∧ ∀ k, ∑ i ∈ range k, x i ≤ 1}

abbrev Space := ↥domain

theorem closed_domain : IsClosed domain := by
  have e : domain = (⋂ i, {x : ℕ → ℝ | 0 ≤ x i}) ∩
      ((⋂ i, ⋂ j, ⋂ (_h : i ≤ j), {x : ℕ → ℝ | x j ≤ x i}) ∩
        (⋂ k, {x : ℕ → ℝ | ∑ i ∈ range k, x i ≤ 1})) := by
    ext x
    simp only [domain,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,Antitone]
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun i =>
    isClosed_le continuous_const (continuous_apply i)) (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply j) (continuous_apply i)
  exact isClosed_iInter fun k => isClosed_le
    (continuous_finsetSum (range k) fun j _ => continuous_apply j) continuous_const

theorem nn (x : Space) (i : ℕ) : 0 ≤ x.val i := x.property.1 i
theorem decreasing (x : Space) : Antitone x.val := x.property.2.1
theorem prefix_le (x : Space) (k : ℕ) : ∑ i ∈ range k, x.val i ≤ 1 := x.property.2.2 k

theorem point (x : Space) (i : ℕ) : x.val i ≤ 1 / ((i:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity),mul_comm,← Nat.cast_succ,← nsmul_eq_mul]
  have e := sum_le_sum (s := range (i+1))
    (fun j hj => decreasing x (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [sum_const,card_range] at e
  exact e.trans (prefix_le ..)

theorem unit (x : Space) (i : ℕ) : x.val i ≤ 1 :=
  (point x i).trans (div_le_one_of_le₀ (by simp) (by positivity))

instance : CompactSpace Space := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_univ_pi (fun _ : ℕ => isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset
    closed_domain ?_
  exact fun y h i _ => ⟨h.1 i,unit ⟨y,h⟩ i⟩

theorem seq_sum (x : Space) : Summable x.val :=
  summable_of_sum_range_le (nn x) (prefix_le x)

theorem seq_le (x : Space) : ∑' i, x.val i ≤ 1 :=
  le_of_tendsto_of_tendsto' (seq_sum x).hasSum.tendsto_sum_nat tendsto_const_nhds (prefix_le x)

theorem pow_sum (x : Space) {k : ℕ} (h : 0 < k) :
    Summable (fun i => (x.val i)^k) :=
  Summable.of_nonneg_of_le (fun i => pow_nonneg (nn x i) _)
    (fun i => pow_le_of_le_one (nn x i) (unit x i) h.ne') (seq_sum x)

theorem continuous_power (h : 2 ≤ k) :
    Continuous fun x : Space => ∑' i, x.val i ^ k := by
  have e : Summable (fun i : ℕ => 1 / ((i:ℝ)+1) ^ k) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k))
  refine continuous_tsum (f := fun i (x : Space) => x.val i ^ k)
    (fun i => ((continuous_apply i).comp continuous_subtype_val).pow _) e ?_
  intro i x
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (nn x i) _)]
  simpa only [div_pow,one_pow] using pow_le_pow_left₀ (nn x i) (point x i) k

def feature (k : ℕ) : C(Space,ℝ) :=
  ⟨fun x => ∑' i, x.val i ^ (k+2),continuous_power (by omega)⟩

theorem first_bound (x : Space) (i k : ℕ) :
    (∑ j ∈ range i, x.val j ^ (k+2)) + x.val i ^ (k+2) ≤ feature k x := by
  rw [← sum_range_succ]
  exact (pow_sum x (show 0 < k+2 by omega)).sum_le_tsum _
    (fun j _ => pow_nonneg (nn x j) _)

theorem tail_bound (x : Space) (i k : ℕ) :
    feature k x ≤ (∑ j ∈ range i, x.val j ^ (k+2)) + x.val i ^ (k+1) := by
  have h := pow_sum x (show 0 < k+2 by omega)
  change (∑' j, x.val j ^ (k+2)) ≤ _
  rw [← h.sum_add_tsum_nat_add i]
  apply add_le_add le_rfl
  have g := (summable_nat_add_iff i).mpr (seq_sum x)
  have l : ∑' j, x.val (j+i) ≤ 1 := by
    have e := seq_le x
    rw [← (seq_sum x).sum_add_tsum_nat_add i] at e
    exact (le_add_of_nonneg_left (sum_nonneg fun j _ => nn x j)).trans e
  refine le_trans ?_ (show (∑' j, x.val i^(k+1)*x.val (j+i)) ≤ x.val i^(k+1) from ?_)
  swap
  · rw [tsum_mul_left]
    exact mul_le_of_le_one_right (pow_nonneg (nn x i) _) l
  refine Summable.tsum_le_tsum ?_ ((summable_nat_add_iff i).mpr h)
    (g.mul_left (x.val i^(k+1)))
  intro j
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (nn ..) (decreasing x (Nat.le_add_left ..)) _) (nn ..)

theorem distinguish {x y : Space} (p : ∀ j < i, x.val j = y.val j)
    (l : y.val i < x.val i) : ∃ k, feature k y < feature k x := by
  have v := (nn y i).trans_lt l
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (nn y i) v.le) ((div_lt_one v).mpr l)
  obtain ⟨k,e⟩ := ((tendsto_add_atTop_nat 1).eventually
    (h.eventually (gt_mem_nhds v))).exists
  have t : (y.val i / x.val i)^(k+1) < x.val i := e
  rw [div_pow,div_lt_iff₀ (pow_pos v _),← pow_succ'] at t
  refine ⟨k,lt_of_le_of_lt (tail_bound y i k)
    (lt_of_lt_of_le (add_lt_add_of_le_of_lt ?_ t) (first_bound x i k))⟩
  exact (sum_congr rfl fun j h => congrArg (fun a : ℝ => a ^ (k+2))
    (p j (mem_range.mp h)).symm).le

theorem separates {x y : Space} (e : x ≠ y) : ∃ k, feature k x ≠ feature k y := by
  have h : ∃ i, x.val i ≠ y.val i := by
    by_contra! n
    exact e (Subtype.ext (funext n))
  have a := Nat.find_spec h
  have p : ∀ j < Nat.find h, x.val j = y.val j :=
    fun j u => not_not.mp (Nat.find_min h u)
  rcases lt_or_gt_of_ne a with l|l
  · obtain ⟨k,b⟩ := distinguish (fun j u => (p j u).symm) l
    exact ⟨k,b.ne⟩
  obtain ⟨k,b⟩ := distinguish p l
  exact ⟨k,b.ne'⟩

end Simplex

end PD3
