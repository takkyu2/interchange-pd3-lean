module

public import PD3.PowerDecay

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
variable {f g h : ℕ → ℝ}

namespace PowerDecay

theorem max_abs (u : PowerDecay f) (v : PowerDecay g) :
    PowerDecay (fun n => max |f n| |g n|) := by
  obtain ⟨k,p,b⟩ := u.below
  obtain ⟨l,_,c⟩ := v.below
  refine ⟨max k l,p.trans_le (le_max_left ..),?_⟩
  filter_upwards [b _ (le_max_left k l),c _ (le_max_right k l)] with n hn en
  rcases le_total |f n| |g n| with z|z
  · rwa [max_eq_right z,abs_abs]
  rwa [max_eq_left z,abs_abs]

theorem add (u : PowerDecay f) (v : PowerDecay g) :
    PowerDecay (fun n => f n + g n) := by
  refine ((u.max_abs v).prod (slow_const 2)).mono (Eventually.of_forall fun n => ?_)
  rw [two_mul]
  exact (abs_add_le ..).trans (add_le_add (le_max_left ..) (le_max_right ..))

theorem sqrt (u : PowerDecay f) : PowerDecay (fun n => √(f n)) := by
  obtain ⟨k,p,b⟩ := u
  refine ⟨2*k,by positivity,?_⟩
  filter_upwards [b] with n hn
  rw [abs_of_nonneg (sqrt_nonneg _),pow_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _)
    ((pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt (le_abs_self _)) 2).trans_eq
      (sq_sqrt (abs_nonneg _))) k) (sideR_pos n).le).trans hn

theorem inv (k : ℕ) (p : 0 < k) (h : ∀ᶠ n in atTop, sideR n ≤ f n ^ k) :
    PowerDecay (fun n => (f n)⁻¹) := by
  refine ⟨k,p,?_⟩
  filter_upwards [h] with n hn
  have a : sideR n ≤ |f n| ^ k := hn.trans (by rw [← abs_pow]; exact le_abs_self _)
  rw [abs_inv,inv_pow,inv_mul_le_iff₀ ((sideR_pos n).trans_le a),mul_one]
  exact a

end PowerDecay

end Gap.Wind

end PD3
