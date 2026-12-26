module

public import PD3.SpectrumModes

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {V S Y Z W A H : ℝ}

def charge (M K : ℝ) (d τ e : ℕ) (V S : ℝ) :=
  M^2 * (1 + base K d τ)*V + 4*(e+1:ℝ)*S

def Fits (M : ℝ) (N d : ℕ) := 1 ≤ M ∧ M ≤ d ∧ M^2 ≤ N

theorem Fits.positive (m : Fits M N d) : 0 < M := zero_lt_one.trans_le m.1

theorem Fits.mono (m : Fits M N d) : M ≤ M^2 := by
  simpa only [_root_.sq] using le_mul_of_one_le_left m.positive.le m.1

theorem Fits.step (m : Fits M N d) (y : 0 ≤ Y) :
    M*(Y/d) ≤ Y := by
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (m.positive.trans_le m.2.1)).mpr
    ((mul_le_mul_of_nonneg_right m.2.1 y).trans_eq (mul_comm ..))

theorem Fits.last (m : Fits M N d) (z : 0 ≤ Z) :
    M^2*(Z/N) ≤ Z := by
  rw [← mul_div_assoc]
  exact (div_le_iff₀ ((m.positive.trans_le m.mono).trans_le m.2.2)).mpr
    ((mul_le_mul_of_nonneg_right m.2.2 z).trans_eq (mul_comm ..))

theorem Bound.both (a : Bound K M d τ e V S Y Z)
    (m : Fits M N d) (v : 0 ≤ V) (y : 0 ≤ Y) (z : 0 ≤ Z) :
    M*(V+Y+Z/d) ≤ charge M K d τ e V S ∧
    M^2*(V+Y/d+Z/N) ≤ charge M K d τ e V S := by
  have h := mul_le_mul_of_nonneg_right m.mono (show 0 ≤ base K d τ * V by
    unfold base
    positivity)
  have b : M^2*V + M*Y + Z ≤ charge M K d τ e V S := by
    unfold charge
    linarith only [h,a.1,a.2]
  constructor
  · simp only [mul_add]
    exact le_trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right m.mono v) le_rfl) (m.step z)) b
  simp only [mul_add]
  have u : M^2*(Y/d) ≤ M*Y := by
    rw [_root_.sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (m.step y) m.positive.le
  exact le_trans (add_le_add (add_le_add le_rfl u) (m.last z)) b

end Spectrum
end Gap

end PD3
