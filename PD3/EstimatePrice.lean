module

public import PD3.FactorPrice

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid Toth34.Slots Gap Gap.Canopy Two
namespace Pulse

set_option synthInstance.maxSize 512
variable {B J j j₀ R k g r n : ℕ} {s d t low : ℝ} {P : Profile B}

open Real
variable {a m : ℝ} {W : ℕ}

variable {D o l : ℝ}

theorem estimate_price (p : 512 ≤ a) (h : a^1000 ≤ V n)
    (d : V n/a^2 ≤ D) (x : V n/a^11 ≤ (r:ℝ)) (y : (g:ℝ) ≤ V n/a^50)
    (b : m ≤ a^101) (u : o ≤ 1/V n^4) (t : l ≤ V n/a^50) :
    estimate (Point 3 n) r g D m l o ≤ 205/a := by
  have q : 1 ≤ a := by linarith
  have vp := V_pos n
  have k : a ≤ V n := by simpa using (pow_le_pow_right₀ q (by decide : 1 ≤ 1000)).trans h
  have w : m ≤ V n/a^50 := b.trans (allow q h (by decide))
  have z : 1+8*V n^3 ≤ 9*V n^3 := by
    linarith only [one_le_pow₀ (n := 3) (by linarith : 1 ≤ V n)]
  have e : (1+8*V n^3)*o ≤ 9/a := by
    refine (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1+8*V n^3)).trans ?_
    refine (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ 1/V n^4)).trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 9)
      (by positivity) k)
    field_simp
    exact le_rfl
  have dp : 0 < D := lt_of_lt_of_le (by positivity) d
  have rp : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) x
  have f : (V n^2/((r:ℝ)^2*D))*(4*l+96*g+64*m) ≤ 164/a := by
    have j : 4*l+96*g+64*m ≤ 164*(V n/a^25) := by
      linarith only [t,y,w,ratio q vp.le (by decide : 25 ≤ 50)]
    refine (mul_le_mul_of_nonneg_left j
      (by positivity : 0 ≤ V n^2/((r:ℝ)^2*D))).trans ?_
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg (V n))
      (by positivity) (mul_le_mul (pow_le_pow_left₀ (by positivity) x 2)
        d (by positivity) (sq_nonneg _))) (by positivity : 0 ≤ 164*(V n/a^25))).trans ?_
    field_simp
    exact le_rfl
  have i : (32*g:ℝ)/D ≤ 32/a := by
    rw [div_le_iff₀ dp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 32/a))
    exact (mul_le_mul_of_nonneg_left (y.trans (ratio q vp.le (by decide : 3 ≤ 50)))
      (by norm_num : (0:ℝ) ≤ 32)).trans_eq (by field_simp)
  rw [estimate,vol_eq]
  exact (add_le_add e (add_le_add f i)).trans_eq (by ring)

theorem budget_price (p : 512 ≤ a) (h : a^1000 ≤ V n)
    (l : Probe.lossCost (Point 3 n) B J r R (32*s/(1/a^10)) (1/a^10) (4*m) ≤ V n / a^227)
    (v : Fine.sampling (Point 3 n) s d (1/a^10) * (8*vol (Point 3 n)^2) ≤ 1) :
    Fine.budget (Point 3 n) B J r R s d (1/a^10) m ≤ V n / a^50 := by
  have q : 1 ≤ a := by linarith
  exact combine_power (by linarith) (V_pos n).le
    (l.trans (ratio q (V_pos n).le (by decide))) (v.trans (by
      simpa using allow q h (i := 0) (j := 51) (by decide)))

end Pulse

end PD3
