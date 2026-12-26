module

public import PD3.PhysicalExchange
public import PD3.Exponents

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

def height (B n : ℕ) := 2 * depth B (period B) n + 1

theorem big_period (b : 100000 ≤ B) : 10 ≤ period B := by unfold period; omega

theorem local_laws (b : 100000 ≤ B) (P : Profile B) :
    ∀ᶠ n in atTop, depth B (period B) n ≤ level B n ∧ height B n ≤ level B n ∧
      width B (B^P.n) (depth B (period B) n) ≤ locality B n ∧
      2*locality B n+16 ≤ B^height B n ∧ 16*locality B n ≤ side n := by
  have u := big_period b
  have q := span_top (B := B) (by omega) (W := period B) (by omega)
  filter_upwards [q.eventually (eventually_ge_atTop (Canopy.factor B*B^P.n+16)),
    level_ok b P.a,(depth_top (B := B) (by omega) (W := period B) (by omega)).eventually
      (eventually_ge_atTop 1)] with n e g h
  let j := depth B (period B) n
  let z := Gap.span B (period B) n
  have r : 16 ≤ z := by unfold z; omega
  have a : height B n ≤ level B n := by
    have l : j * period B ≤ level B n := Nat.div_mul_le_self _ _
    change 1 ≤ j at h
    change 2*j+1 ≤ _
    nlinarith
  refine ⟨Nat.div_le_self ..,a,by
    unfold locality; rw [pow_two]; exact Nat.mul_le_mul_right z (by omega),?_,?_⟩
  · rw [height,pow_succ,mul_comm 2 j,pow_mul]
    change 2*z^2 + 16 ≤ z^2 * B
    nlinarith [Nat.mul_le_mul_left (z^2) b]
  refine le_trans ?_ (fit_span g.1 (W := period B) (r := 3) (by omega))
  change 16*z^2 ≤ z^3
  rw [pow_succ' _ 2]
  exact Nat.mul_le_mul_right _ r

theorem delay_scale (z : 1 ≤ R) (p : 126 ≤ a) (u : (R:ℝ)^3 ≤ a) :
    (Probe.delay R:ℝ)+1 ≤ a^2 := by
  have e : (4*(R:ℝ)+1)^3 ≤ (5*(R:ℝ))^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith [(show (1:ℝ) ≤ R by exact_mod_cast z)]) _
  rw [mul_pow] at e
  unfold Probe.delay
  push_cast
  nlinarith

def count (B R : ℕ) : ℕ := 2*(2+(R+30000*B*B))+1

theorem floor_scale (b : 100000 ≤ B) (P : Profile B) (h : 0 < d) :
    ∀ᶠ n in atTop, V n / base B n ^ 2 ≤
      floorRate (Point 3 n) B (height B n) (locality B n) P.n d ∧
      (Probe.delay (locality B n):ℝ)+1 ≤ base B n ^ 2 := by
  have u := big_period b
  have q := duration_pos h
  let C := count B (B^P.n)
  have y := base_top (B := B) (by omega)
  filter_upwards [y.eventually (eventually_ge_atTop (512*(C:ℝ)^3/duration d)),
    y.eventually (eventually_ge_atTop 126)] with n v w
  have l := local_pow (B := B) (by omega) n
  let z := locality B n
  have p : 1 ≤ z := pow_pos (pow_pos (show 0 < B by omega) _) _
  have e : 2*Gap.radius B (height B n) z (B^P.n)+1 ≤ C*z := by
    have f : B^height B n = z*B := by
      unfold height z locality Gap.span
      rw [pow_succ,mul_comm 2 (depth ..),pow_mul]
    rw [Gap.radius,f]
    unfold C count
    nlinarith only [p,Nat.le_mul_of_pos_right (B^P.n) p]
  refine ⟨?_,delay_scale p w l⟩
  have bp := base_pos B n
  have k : 512*((2*Gap.radius B (height B n) z (B^P.n)+1:ℕ):ℝ)^3 ≤
      duration d * base B n ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr e) 3) (by norm_num : (0:ℝ) ≤ 512)).trans ?_
    rw [Nat.cast_mul,mul_pow,← mul_assoc,pow_two,← mul_assoc]
    exact mul_le_mul ((div_le_iff₀' q).mp v) l (by positivity) (by positivity)
  rw [floorRate,vol_eq,minRate]
  conv_lhs => rw [← one_mul (V n),mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (V_pos n).le
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact k

end Pulse

end PD3
