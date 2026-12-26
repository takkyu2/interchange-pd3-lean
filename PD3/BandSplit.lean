module

public import PD3.PayReturn
public import PD3.LatticeSlow

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open Gap Gap.Wind
set_option synthInstance.maxSize 512
variable {s z : ℝ} {n t a b m M j k : ℕ}

theorem band_piece (s : ℝ) (n : ℕ) (ω : Ω) (a b M : ℕ) (x : Loc) (hx : x ∈ sites 3 n)
    (r : a+j ≤ b) (q : a+k ≤ b) (y : b ≤ M) :
    siteTerm s n b (j+k) x ω - siteTerm s n M (j+k) x ω ≤
      2 * (restrictedTerm s n a M j x ω +
        restrictedTerm s n a M k ((box s n ω)^[j] x) ω) := by
  have nn := mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (add_nonneg (term_nn s n a M j x ω)
      (term_nn s n a M k ((box s n ω)^[j] x) ω))
  by_cases h : Long (box s n ω) x M
  · have l : Long (box s n ω) x b := fun i t => h i (lt_of_lt_of_le t y)
    rwa [siteTerm,siteTerm,ite_eq_left h,ite_eq_left l,sub_self]
  by_cases l : Long (box s n ω) x b
  · have u := long_shift (box_inj s n ω) x M j
    have w := long_shift (box_inj s n ω) x b j
    have hx' := iterate_mem (box_mem s n ω) hx j
    have v := (duration s n ω hx b).mp l
    have r₁ := Nat.le_of_not_gt (mt (duration s n ω hx M).mpr h)
    have v' := (duration s n ω hx' b).mp (w.mpr l)
    have r₂ := Nat.le_of_not_gt (mt (duration s n ω hx' M).mpr (mt u.mp h))
    simp only [restrictedTerm,siteTerm,ite_eq_right h,ite_eq_left l,
      ite_eq_left ((duration s n ω hx (j-1)).mpr (by omega)),
      ite_eq_left ((duration s n ω hx' (k-1)).mpr (by omega)),
      ind_true (And.intro (r.trans_lt v) r₁),ind_true (And.intro (q.trans_lt v') r₂),mul_one,sub_zero]
    simp only [timeSq,leg_sum,Pi.add_apply,Int.cast_add]
    nlinarith only [sq_nonneg ((S s n ω x j 0:ℝ)-(S s n ω ((box s n ω)^[j] x) k 0:ℝ))]
  rwa [siteTerm,siteTerm,ite_eq_right h,ite_eq_right l,sub_self]

def bandAvg (s : ℝ) (n a M m : ℕ) (ω : Ω) :=
  (∑ x ∈ sites 3 n, restrictedTerm s n a M m x ω) / V n

theorem band_integrable (hs : 0 < s) (n a M m : ℕ) :
    Integrable (bandAvg s n a M m) (law 3 s) :=
  (integrable_finsetSum _ (fun _ hx => restricted_int hs _ _ _ hx)).div_const _

theorem bandAvg_le (hs : 0 < s) (h : effective s n a M z) (p : 0 < m) (e : m ≤ volumeN n) :
    (∫ ω, bandAvg s n a M m ω ∂law 3 s) ≤ m * z := by
  unfold bandAvg
  rw [integral_div,integral_finsetSum _ (fun _ hx => restricted_int hs a M m hx)]
  refine (div_le_div_of_nonneg_right (sum_le_sum (h m p e)) (V_pos n).le).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,size_eq]
  exact mul_div_cancel_left₀ _ (V_pos n).ne'

theorem band_sum (s : ℝ) (n : ℕ) (ω : Ω) (r : a+j ≤ b) (q : a+k ≤ b) (y : b ≤ M) :
    spaceAvg s n b (j+k) ω - spaceAvg s n M (j+k) ω ≤
      2 * (bandAvg s n a M j ω + bandAvg s n a M k ω) := by
  have h := sum_le_sum (s := sites 3 n) fun x hx => band_piece s n ω a b M x hx r q y
  have z := sum_reindex (sites 3 n) ((box s n ω)^[j]) ((box_inj s n ω).iterate _)
    (fun _ hx => iterate_mem (box_mem s n ω) hx _)
    (fun x => restrictedTerm s n a M k x ω)
  rw [← mul_sum,sum_add_distrib,z,sum_sub_distrib] at h
  unfold spaceAvg bandAvg
  rw [← add_div,← mul_div_assoc,← sub_div]
  exact div_le_div_of_nonneg_right h (V_pos n).le

theorem band_split (hs : 0 < s) (h : effective s n a M z) (r : a+j ≤ b) (q : a+k ≤ b)
    (y : b ≤ M) (p : 0 < j) (p' : 0 < k) (l : j+k ≤ volumeN n) :
    before s n b (j+k) - before s n M (j+k) ≤ 2*((j+k:ℕ):ℝ)*z := by
  have u := band_integrable hs n a M j
  have v := band_integrable hs n a M k
  have c := integral_mono ((avg_int hs n b (j+k)).sub (avg_int hs n M (j+k)))
    ((u.add v).const_mul 2) (band_sum s n · r q y)
  rw [integral_sub' (avg_int hs ..) (avg_int hs ..),avg_expect hs,avg_expect hs,
    integral_const_mul,integral_add' u v] at c
  exact c.trans ((mul_le_mul_of_nonneg_left (add_le_add (bandAvg_le hs h p (by omega))
    (bandAvg_le hs h p' (by omega))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by push_cast;ring))



theorem band_clip (hs : 0 < s) (h : effective s n a M z) (r : 2*a+2 ≤ b)
    (y : b ≤ M) (p : 2 ≤ t) (t' : t ≤ b) (l : b ≤ volumeN n) :
    before s n (b-1) t - before s n M t ≤ 2*(t:ℝ)*z := by
  let j := t / 2
  let k := t - j
  have e : j+k = t := by unfold k j; omega
  rw [← e]
  unfold k j
  apply band_split hs h <;> omega



end Pin

end PD3
