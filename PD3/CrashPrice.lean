module

public import PD3.WindowScale
public import PD3.PhysicalExchange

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

theorem decay (b : 100000 ≤ B) (x : Levels) :
    ∀ᶠ n in atTop, exp (-base B n) ≤ 1 / V n^8 := by
  have y := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (period B * 8)).comp
    (base_top (B := B) (by omega))
  filter_upwards [level_ok b x,
    (depth_top (B := B) (by omega) (by decide : 0 < 100)).eventually (eventually_ge_atTop 1),
    y.eventually (ge_mem_nhds zero_lt_one)] with n g h v
  have e := pow_le_pow_left₀ (V_pos n).le (base_upper g.1 h) 8
  rw [← pow_mul] at e
  rw [le_div_iff₀' (pow_pos (V_pos n) _)]
  exact (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans v

theorem outage_price (q : 512 ≤ a) (h : a^1000 ≤ V n) (tp : 0 ≤ t)
    (u : t^103 ≤ V n) (l : a^99 ≤ m) (f : V n/a^51 ≤ (g:ℝ))
    (c : ((J:ℝ)+1)*V n^10 ≤ 2^(2^j)) (z : exp (-a) ≤ 1/V n^8) :
    Fine.outage (Point 3 n) J j g m t ≤ 1 / V n ^ 4 := by
  have p : 1 ≤ a := by linarith
  have b : 0 < a := by linarith
  have vp := V_pos n
  have s : a ≤ V n := by simpa using (pow_le_pow_right₀ p (by decide : 1 ≤ 1000)).trans h
  have v : 512 ≤ V n := q.trans s
  have m₁ : a ≤ m := by simpa using (pow_le_pow_right₀ p (by decide : 1 ≤ 99)).trans l
  have m₂ : a ≤ (g:ℝ)*(m/V n) := by
    have e : a^52 ≤ m := (pow_le_pow_right₀ p (by decide : 52 ≤ 99)).trans l
    refine le_trans ?_ (mul_le_mul f (div_le_div_of_nonneg_right e vp.le)
      (by positivity) (Nat.cast_nonneg _))
    field_simp; exact le_rfl
  have e₁ : exp (-m) ≤ 1/V n^8 := (Real.exp_le_exp.mpr (by linarith)).trans z
  have e₂ : exp (-(4*m)/2) ≤ 1/V n^8 := (Real.exp_le_exp.mpr (by linarith)).trans z
  have e₃ : exp (-(g:ℝ)*(m/V n)) ≤ 1/V n^8 := (Real.exp_le_exp.mpr
    (by rw [neg_mul]; exact neg_le_neg m₂)).trans z
  have x : V n * failureCost (Point 3 n) J j (t^103) ≤ V n / V n^8 := by
    rw [failureCost,vol_eq,one_div,inv_pow,← div_eq_mul_inv]
    calc
      _ = (((J:ℝ)+1)*V n^10 / 2^(2^j)) * (t^103 / V n^8) := by field_simp
      _ ≤ 1 * (V n / V n^8) := mul_le_mul ((div_le_one (by positivity)).mpr c)
        (div_le_div_of_nonneg_right u (by positivity)) (by positivity) zero_le_one
      _ = _ := one_mul _
  rw [Fine.outage,vol_eq]
  refine (add_le_add x (add_le_add e₁ (add_le_add e₂
    (mul_le_mul_of_nonneg_left e₃ vp.le)))).trans ?_
  rw [← mul_div_assoc,mul_one,← add_div,← add_div,← add_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans ?_ (pow_add (V n) 4 4).symm.le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have y := pow_le_pow_right₀ (by linarith : 1 ≤ V n) (by decide : 2 ≤ 4)
  nlinarith

theorem exp_side (q : 1 ≤ a) (p : 0 < d) (h : 2/d ≤ a)
    (z : exp (-a) ≤ 1/V n^8) : exp (-(d/(1/a^10))/2) ≤ 1/V n^8 := by
  refine le_trans (Real.exp_le_exp.mpr ?_) z
  rw [one_div,div_inv_eq_mul]
  have e : 2*a ≤ d * a^10 :=
    (mul_le_mul_of_nonneg_right ((div_le_iff₀' p).mp h) (by positivity : 0 ≤ a)).trans
      (by
        rw [mul_assoc,← pow_two]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q (by decide)) p.le)
  linarith

theorem tiny_sample (p : 512 ≤ a) (h : a^1000 ≤ V n) (u : 0 < d) (v : 0 < s)
    (e : 2/d ≤ a) (f : 2/(32*s) ≤ a) (z : exp (-a) ≤ 1/V n^8) :
    Fine.sampling (Point 3 n) s d (1/a^10) * (8*vol (Point 3 n)^2) ≤ 1 := by
  have q : 1 ≤ a := by linarith
  have vp := V_pos n
  have k : a ≤ V n := by simpa using (pow_le_pow_right₀ q (by decide : 1 ≤ 1000)).trans h
  have w : 72 ≤ V n ^ 5 := by
    refine (show 72 ≤ V n by linarith).trans ?_
    simpa using (pow_le_pow_right₀ (by linarith : 1 ≤ V n) (by decide : 1 ≤ 5))
  rw [Fine.sampling,vol_eq]
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (exp_side q u e z) (by positivity : 0 ≤ 8*V n))
    (mul_le_mul_of_nonneg_left (exp_side q (by positivity) f z) vp.le))
    (by positivity : 0 ≤ 8 * V n ^ 2)).trans ?_
  calc
    _ = 72 / V n^5 := by field_simp; ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr w

end Pulse

end PD3
