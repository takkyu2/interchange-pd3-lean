module

public import PD3.RestrictedInt

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Wind
open Pin PD3.Dyadic
variable {s : ℝ} {n m a M i : ℕ} {ω : Ω} {C : Finset Loc}

def effective (s : ℝ) (n a M : ℕ) (z : ℝ) :=
  ∀ m : ℕ, 0 < m → m ≤ volumeN n → ∀ x ∈ sites 3 n,
    (∫ ω, restrictedTerm s n a M m x ω ∂law 3 s) ≤ m * z

variable {z : ℝ}

theorem billAt_mean (hs : 0 < s) (p : effective s n a M z) {x : Loc} (hx : x ∈ sites 3 n) :
    (∫ ω, billAt s n a M ω x ∂law 3 s) ≤ 4 * (scales n:ℝ) * z := by
  unfold billAt
  rw [integral_const_mul,integral_finsetSum _ (fun i _ =>
    (restricted_int hs a M (2^i) hx).div_const ((2:ℝ)^i)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (sum_le_sum (g := fun _ => z) ?_).trans_eq (by rw [sum_const,nsmul_eq_mul,card_range])
  intro i hi
  rw [integral_div,div_le_iff₀ (by positivity)]
  exact (p _ (by positivity) (leg_fits (mem_range.mp hi)) x hx).trans_eq (by push_cast; ring)

theorem bill_mean (hs : 0 < s) (p : effective s n a M z) :
    (∫ ω, arcBill s n a M ω ∂law 3 s) ≤ 4 * (scales n:ℝ) * z := by
  unfold arcBill
  rw [integral_div,integral_finsetSum _ (fun _ hx => billAt_int hs a M hx)]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun _ hx => billAt_mean hs p hx)
    (V_pos n).le).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,size_eq]
  exact mul_div_cancel_left₀ _ (V_pos n).ne'

theorem compare_short (hs : 0 < s) (p : effective s n a M z) :
    (∫ ω, shortEnergy s n M ω ∂law 3 s) ≤
      (∫ ω, shortEnergy s n (2*a+1) ω ∂law 3 s) + 4 * (scales n:ℝ) * z := by
  have g := integral_mono (short_int hs n M)
    ((short_int hs n (2*a+1)).add (bill_int hs n a M)) (all_bills s n a M)
  rw [integral_add' (short_int hs n _) (bill_int hs n a M)] at g
  exact g.trans (add_le_add le_rfl (bill_mean hs p))

end Gap.Wind

end PD3
