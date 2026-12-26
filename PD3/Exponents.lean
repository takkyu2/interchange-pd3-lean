module

public import PD3.GapRisk

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid Toth34.Slots Gap Gap.Canopy
namespace Pulse

set_option synthInstance.maxSize 512
variable {B J j j₀ R k g r n : ℕ} {s d t low : ℝ} {P : Profile B}

open Real
variable {a m : ℝ} {W : ℕ}

/-- One small power of the volume and two cutoffs. -/
def base (B n : ℕ) : ℝ := (2:ℝ)^depth B 100 n
def thin (B n : ℕ) := 1 / base B n ^ 10
def window (B n : ℕ) := ⌊V n / base B n ^ 10⌋₊
def gap (B n : ℕ) := ⌊V n / base B n ^ 50⌋₊
def period (B : ℕ) := 10000*B
def locality (B n : ℕ) := (span B (period B) n)^2

theorem base_pos (B n : ℕ) : 0 < base B n := by unfold base; positivity
theorem base_top (h : 1 < B) : Tendsto (base B) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
    (depth_top h (by decide : 0 < 100))

theorem base_powers (v : RangeOK B (side n) (level B n)) :
    base B n ^ 100 ≤ 2 ^ level B n ∧ (2:ℝ)^level B n ≤ 2^100 * base B n ^ 100 ∧
    base B n ^ 400 ≤ 16 ^ level B n ∧ base B n ^ 1000 ≤ V n := by
  let J := level B n
  have p : depth B 100 n*100 ≤ J := Nat.div_mul_le_self ..
  have e : J ≤ 100 + depth B 100 n*100 := by
    linarith only [show J ≤ 100*(depth B 100 n+1) from level_up _ _ (by decide)]
  have l := Nat.pow_le_pow_right (by decide : 0 < 2) p
  have b : 2^10 ≤ B := by norm_num; linarith [v.base]
  have q : (2^10)^J ≤ volumeN n := (Nat.pow_le_pow_left b _).trans
    (v.large.trans (Nat.le_pow (by decide : 0 < 3)))
  unfold base
  refine ⟨?_,?_,?_,?_⟩
  · rw [← pow_mul]
    exact_mod_cast l
  · rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) e
  · rw [← pow_mul,show (16:ℝ) = 2^4 by norm_num,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    change _ ≤ 4 * J
    omega
  unfold V
  rw [← pow_mul]
  rw [← pow_mul] at q
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show depth B 100 n*1000 ≤ 10*J by omega)).trans q

theorem base_upper (v : RangeOK B (side n) (level B n)) (p : 1 ≤ depth B 100 n) :
    V n ≤ base B n ^ period B := by
  let J := level B n
  have f : 4*(J+2) ≤ depth B 100 n*10000 := by
    linarith only [p,show J ≤ 100*(depth B 100 n+1) from level_up _ _ (by decide)]
  have e : B*(4*(J+2)) ≤ depth B 100 n*period B :=
    (Nat.mul_le_mul_left B f).trans_eq (by unfold period; ring)
  have g : volumeN n ≤ 2^(depth B 100 n*period B) :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos J)).trans
      ((volume_pow v).trans (Nat.pow_le_pow_right (by decide) e))
  unfold V base
  rw [← pow_mul]
  exact_mod_cast g

theorem local_pow (_b : 1 < B) (n : ℕ) :
    (locality B n:ℝ)^3 ≤ base B n := by
  let j := depth B (period B) n
  have p : B*(j*(2*3)) ≤ depth B 100 n := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
    calc
      _ = j*(600*B) := by ring
      _ ≤ j*period B := Nat.mul_le_mul_left _ (by unfold period; omega)
      _ ≤ _ := Nat.div_mul_le_self ..
  unfold base locality Gap.span
  rw [Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul]
  have f : B ^ (j*(2*3)) ≤ 2 ^ depth B 100 n := (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := B)).le (j*(2*3))).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) p)
  exact_mod_cast f

theorem big_cover (b : 100000 ≤ B) (w : 0 < W) (a : Levels) :
    ∀ᶠ n in atTop, ((level B n:ℝ)+1)*V n^10 ≤ 2^(2^depth B W n) := by
  have d := depth_top (B := B) (by omega) w
  filter_upwards [level_ok b a,d.eventually (eventually_ge_atTop (4+B*(4*(2*W+2))*10))]
    with n h l
  let j := depth B W n
  let J := level B n
  have p : 4 ≤ j := by unfold j; omega
  have e : J+2 ≤ (2*W+2)*j := by
    have q : J ≤ W*(j+1) := level_up _ _ w
    nlinarith [Nat.le_mul_of_pos_right W (by omega : 0 < j)]
  have f : B*(4*(J+2))*10 ≤ j^2 := by
    have i := Nat.mul_le_mul_left B (Nat.mul_le_mul_left 4 e)
    have k : 4+B*(4*(2*W+2))*10 ≤ j := l
    nlinarith only [Nat.mul_le_mul_right j k,i,Nat.zero_le j]
  have z : (J+1)*volumeN n^10 ≤ 2^(2^j) := by
    refine (Nat.mul_le_mul_right _ (Nat.le_pow (by decide : 0 < 10))).trans ?_
    rw [← mul_pow]
    refine (Nat.pow_le_pow_left (volume_pow h.1) 10).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (f.trans (quadratic p))
  unfold V
  exact_mod_cast z

theorem marks_range (b : 100000 ≤ B) (x : Levels) :
    ∀ᶠ n in atTop, base B n ^ 99 ≤ capacity x (level B n) ∧
      capacity x (level B n) ≤ base B n ^ 101 := by
  have t := base_top (B := B) (by omega)
  have p := (mult_bounds x 0).1
  filter_upwards [level_ok b x,t.eventually (eventually_ge_atTop (1/Grid.multiplier x)),
    t.eventually (eventually_ge_atTop (Grid.multiplier x * 2^100))] with n g u v
  obtain ⟨r,q,_⟩ := base_powers g.1
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left r p.le)
    rw [pow_succ' _ 99,← mul_assoc]
    exact le_mul_of_one_le_left (by have := base_pos B n; positivity) ((div_le_iff₀' p).mp u)
  refine (mul_le_mul_of_nonneg_left q p.le).trans ?_
  rw [← mul_assoc,pow_succ' _ 100]
  exact mul_le_mul_of_nonneg_right v (by have := base_pos B n; positivity)

end Pulse

end PD3
