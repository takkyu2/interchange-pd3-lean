module

public import PD3.Crest

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Dyadic
open Real Pin TraceArc Gap.Wind
variable {s : ℝ} {n t j i : ℕ} {x : Loc} {ω : Ω}


def rootMax (s : ℝ) (n t : ℕ) (x : Loc) (ω : Ω) :=
  (range (t+1)).sup' (included t) (fun a => siteTerm s n (a-1) a x ω)

theorem root_nn (s : ℝ) (n t : ℕ) (x : Loc) (ω : Ω) : 0 ≤ rootMax s n t x ω := by
  refine le_trans ?_ (le_sup' (fun a => siteTerm s n (a-1) a x ω)
    (mem_range.mpr (Nat.succ_pos t)))
  simp [siteTerm,timeSq,S]

theorem root_meas (s : ℝ) (n t : ℕ) (x : Loc) : Measurable (rootMax s n t x) :=
  measurable_obs s n fun _ f l =>
    (range (t+1)).sup' (included t) fun a =>
      if Long f x (a-1) then (((∑ i ∈ range a, l (f^[i] x)) 0:ℤ):ℝ)^2 else 0

theorem root_le_price (s : ℝ) (ω : Ω) (t : ℕ) (hx : x ∈ sites 3 n) :
    rootMax s n t x ω ≤ ∑ a ∈ range t, price s n ω ((box s n ω)^[a] x) := by
  refine sup'_le _ _ fun j h => ?_
  unfold siteTerm
  split
  next y =>
    rw [duration s n ω hx] at y
    exact (simple_price hx (by omega : j ≤ life s n x ω)).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_of_lt_succ (mem_range.mp h)))
        fun _ _ _ => price_nn ..)
  exact sum_nonneg fun _ _ => price_nn ..

def rootAverage (s : ℝ) (n t : ℕ) (ω : Ω) :=
  (∑ x ∈ sites 3 n, rootMax s n t x ω) / V n

theorem root_price (s : ℝ) (n t : ℕ) (ω : Ω) :
    rootAverage s n t ω ≤ t * total s n ω := by
  have h := sum_le_sum (s := sites 3 n) fun x hx => root_le_price s ω t hx
  have e (a) := sum_reindex (sites 3 n) ((box s n ω)^[a]) ((box_inj s n ω).iterate a)
    (fun _ hx => iterate_mem (box_mem s n ω) hx _) (price s n ω)
  rw [sum_comm] at h
  simp only [e,sum_const,card_range,nsmul_eq_mul] at h
  rw [rootAverage,total,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (V_pos n).le

end Dyadic

end PD3
