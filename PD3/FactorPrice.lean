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

variable {v F K : ℝ}

theorem transfer_power (p : 0 < a) (v : ℝ) (i j : ℕ) :
    a^i * (v / a^(j+i)) = v/a^j := by
  rw [pow_add]
  field_simp

theorem combine_power (p : 2 ≤ a) (q : 0 ≤ v) {x y : ℝ} {j : ℕ}
    (u : x ≤ v/a^(j+1)) (w : y ≤ v/a^(j+1)) :
    x+y ≤ v/a^j := by
  linarith only [u,w,advance (show 1 ≤ a by linarith) q p (j := j)]

theorem cost_roots (p : 512 ≤ a) (z : a^1000 ≤ v) (e : 1+32*s ≤ a) :
    √(v*((1+32*s/(1/a^10))/(1/a^10))) ≤ v/a^489 ∧
    √(8*Probe.constant (32*s/(1/a^10)) (1/a^10)) ≤ a^12 := by
  have q : 1 ≤ a := by linarith
  have vp : 0 < v := lt_of_lt_of_le (by positivity) z
  have b : (1+32*s/(1/a^10))/(1/a^10) ≤ a^22 := by
    simp only [one_div,div_inv_eq_mul]
    have y : 1+32*s*a^10 ≤ a^11 := by
      linarith only [mul_le_mul_of_nonneg_right e
        (by positivity : 0 ≤ a^10),one_le_pow₀ q (n := 10)]
    exact (mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ a^10)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ q (by decide))
  constructor
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity,(mul_le_mul_of_nonneg_left b vp.le).trans ?_⟩
    rw [div_pow,le_div_iff₀ (by positivity),mul_assoc,← pow_mul,← pow_add,pow_two v]
    exact mul_le_mul_of_nonneg_left z vp.le
  rw [Real.sqrt_le_iff,← pow_mul,Probe.constant]
  refine ⟨by positivity,?_⟩
  have f : 1/(1/a^10) ≤ a^22 := by rw [one_div_one_div]; exact pow_le_pow_right₀ q (by decide)
  have t : 48*a^22 ≤ a^(12*2) :=
    (mul_le_mul_of_nonneg_right (by linarith : 48 ≤ a) (by positivity : 0 ≤ a^22)).trans
      (by rw [← pow_succ']; exact pow_le_pow_right₀ q (by decide))
  refine le_trans ?_ t
  calc
    _ ≤ 8 * (3*a^22+3*a^22) := by gcongr
    _ = _ := by ring

theorem factor_price (p : 512 ≤ a) (z : a^1000 ≤ V n) (e : 1+32*s ≤ a)
    (u : (Probe.delay r:ℝ)+1 ≤ a^2) (f : 1+F ≤ a^103) (f₀ : 0 ≤ F)
    (c : ((2*R+1:ℕ):ℝ)^3 ≤ a) (o : oscFactor B R ≤ a) (j : a^400 ≤ 16^J) :
    Probe.factor (Point 3 n) B J r R (32*s/(1/a^10)) (1/a^10) F ≤ V n / a^383 := by
  have h : 0 < a := by linarith
  have vp := V_pos n
  obtain ⟨l,t⟩ := cost_roots p z e
  have os := oscFactor_nn B R
  rw [Probe.factor,vol_eq]
  refine le_trans ?_ (transfer_power h (V n) 2 383).le
  apply mul_le_mul u _ (by positivity) (by positivity)
  refine combine_power (by linarith) vp.le ?_ ?_
  · exact (mul_le_mul f l (by positivity) (by positivity)).trans_eq
      (transfer_power h (V n) 103 386)
  have k := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right o vp.le)
    (by positivity : 0 ≤ (16:ℝ)^J)).trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < a ^ 400) j)
  refine (mul_le_mul c (mul_le_mul k t (by positivity) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_div_assoc,mul_comm _ (a^12),← mul_assoc (a^12),← pow_succ,← mul_assoc,← pow_succ']
  exact transfer_power h (V n) 14 386

theorem row_price (p : 512 ≤ a) (z : a^1000 ≤ V n) (f₀ : 0 ≤ F)
    (l : Probe.factor (Point 3 n) B J r R K low F ≤ V n / a^383) :
    Probe.rowError (Point 3 n) B J r R K low F ≤ V n ^ 2 / a^760 := by
  have q : 1 ≤ a := by linarith
  have vp := V_pos n
  rw [Probe.rowError,vol_eq]
  refine combine_power (by linarith) (sq_nonneg _) ?_ ?_
  · have y : 128 ≤ V n/a^761 :=
      (show 128 ≤ a by linarith).trans (by
        simpa using allow q z (i := 1) (j := 761) (by decide))
    rw [pow_two,mul_div_assoc,mul_comm 128]
    exact mul_le_mul_of_nonneg_left y vp.le
  rw [mul_pow,← mul_assoc,show (2:ℝ)*16^2 = 512 by norm_num]
  have e := pow_le_pow_left₀ (Probe.factor_nn (X := Point 3 n) B J r R K low F f₀) l 2
  rw [div_pow,← pow_mul] at e
  refine (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 512)).trans ?_
  exact (advance q (sq_nonneg _) p (j := 765)).trans (ratio q (sq_nonneg _) (by decide))

theorem loss_price (p : 512 ≤ a) (z : a^1000 ≤ V n) (e : 1+32*s ≤ a)
    (u : (Probe.delay r:ℝ)+1 ≤ a^2) (f : m ≤ a^101) (f₀ : 0 ≤ m)
    (c : ((2*R+1:ℕ):ℝ)^3 ≤ a) (o : oscFactor B R ≤ a) (j : a^400 ≤ 16^J) :
    Probe.lossCost (Point 3 n) B J r R (32*s/(1/a^10)) (1/a^10) (4*m) ≤ V n / a^227 := by
  have q : 1 ≤ a := by linarith
  have h : 0 < a := by linarith
  have vp := V_pos n
  have g : 4*m ≤ a^102 := by
    rw [pow_succ']
    exact mul_le_mul (by linarith) f f₀ h.le
  have w : 1+4*m ≤ a^103 := by
    rw [pow_succ']
    linarith only [g,one_le_pow₀ q (n := 102),
      mul_le_mul_of_nonneg_right (show 2 ≤ a by linarith) (by positivity : 0 ≤ a^102)]
  have y := row_price p z (by positivity : 0 ≤ 4*m)
    (factor_price p z e u w (by positivity) c o j)
  rw [Probe.lossCost]
  refine (mul_le_mul g ?_ (by positivity) (by positivity)).trans_eq
    (transfer_power h (V n) 102 227)
  rw [Real.sqrt_le_iff,div_pow,← pow_mul]
  refine ⟨by positivity,?_⟩
  exact (mul_le_mul g y (Probe.rowError_nn ..) (by positivity)).trans_eq
    (transfer_power h (V n^2) 102 658)

end Pulse

end PD3
