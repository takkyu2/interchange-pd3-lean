module

public import PD3.Exponents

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

variable {v : ℝ}

theorem allow (p : 1 ≤ a) (hz : a^1000 ≤ v) {i j : ℕ} (c : i+j ≤ 1000) :
    a^i ≤ v / a^j := by
  rw [le_div_iff₀ (by positivity),← pow_add]
  exact (pow_le_pow_right₀ p c).trans hz

theorem ratio (p : 1 ≤ a) (z : 0 ≤ v) {i j : ℕ} (c : i ≤ j) :
    v / a^j ≤ v / a^i :=
  div_le_div_of_nonneg_left z (by positivity) (pow_le_pow_right₀ p c)

theorem advance (p : 1 ≤ a) (z : 0 ≤ v) {d : ℝ} (w : d ≤ a) {j : ℕ} :
    d * (v/a^(j+1)) ≤ v/a^j := by
  have q : 0 < a := by linarith
  refine (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ v/a^(j+1))).trans_eq ?_
  rw [pow_succ,← mul_div_assoc]
  field_simp

theorem room_floor (p : 2 ≤ a) (hz : a^1000 ≤ v) {j : ℕ} (h : j+1 ≤ 1000) :
    v / a^(j+1) ≤ (⌊v / a^j⌋₊:ℝ) ∧ (⌊v / a^j⌋₊:ℝ) ≤ v / a^j := by
  have e : 1 ≤ a := by linarith
  have b : 0 < v := lt_of_lt_of_le (by positivity) hz
  refine ⟨?_,Nat.floor_le (by positivity)⟩
  have x := allow e hz (i := 0) (j := j+1) (by omega)
  rw [pow_zero] at x
  linarith only [x,advance e b.le p (j := j),Nat.lt_floor_add_one (v/a^j)]

theorem window_pre (h : 2 ≤ base B n) (hz : base B n^1000 ≤ V n) :
    base B n ≤ (window B n:ℝ) ∧ V n / base B n ^ 11 ≤ (window B n:ℝ) ∧
    2*gap B n ≤ window B n ∧ V n / base B n ^ 51 ≤ (gap B n:ℝ) ∧
    (gap B n:ℝ) ≤ V n / base B n ^ 50 := by
  have p : 1 ≤ base B n := by linarith
  obtain ⟨l,_⟩ := room_floor h hz (j := 10) (by decide)
  have e := room_floor h hz (j := 50) (by decide)
  refine ⟨?_,l,?_,e⟩
  · simpa [window] using (allow p hz (i := 1) (j := 11) (by decide)).trans l
  have q := (mul_le_mul_of_nonneg_left (e.2.trans
    (ratio p (V_pos n).le (i := 12) (by decide))) (by norm_num : (0:ℝ) ≤ 2)).trans
      ((advance p (V_pos n).le h (j := 11)).trans l)
  unfold gap window
  exact_mod_cast q

/-- Enough space for any fixed number of sample points. -/
theorem window_scale (b : 100000 ≤ B) (x : Levels) :
    Tendsto (window B) atTop atTop ∧
    Tendsto (fun n => (window B n:ℝ)/V n) atTop (𝓝 0) ∧
    ∀ c : ℕ, ∀ᶠ n in atTop,
      (c*window B n)^period B*side n ≤ volumeN n^period B := by
  have l := base_top (B := B) (by omega)
  refine ⟨?_,?_,?_⟩
  · apply tendsto_atTop.mpr
    intro m
    filter_upwards [level_ok b x,l.eventually (eventually_ge_atTop 2),
      l.eventually (eventually_ge_atTop (m:ℝ))] with n g h e
    exact_mod_cast e.trans (window_pre h (base_powers g.1).2.2.2).1
  · apply squeeze_zero (fun _ => by unfold V; positivity) _
      (l.const_div_atTop (1:ℝ))
    intro n
    have p : 1 ≤ base B n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    have a := V_pos n
    rw [div_le_div_iff₀ a (by positivity),one_mul]
    have d : (window B n:ℝ) ≤ V n / base B n ^ 10 := Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_left (show base B n ≤ base B n ^ 10 by
      simpa using pow_le_pow_right₀ p (by decide : 1 ≤ 10)) (Nat.cast_nonneg _)).trans
        ((le_div_iff₀ (by positivity)).mp d)
  intro c
  filter_upwards [level_ok b x,l.eventually (eventually_ge_atTop 2),
    l.eventually (eventually_ge_atTop (c:ℝ)),
    (depth_top (B := B) (by omega) (by decide : 0 < 100)).eventually (eventually_ge_atTop 1)]
    with n g h z w
  have p : 1 ≤ base B n := by linarith
  have vp := V_pos n
  have u : (c:ℝ)*window B n ≤ V n / base B n :=
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ V n / base B n ^ 10))
      (Nat.cast_nonneg c)).trans ((advance p vp.le z (j := 9)).trans
        (by simpa using ratio p vp.le (by decide : 1 ≤ 9)))
  have a : (side n:ℝ) ≤ V n := Nat.cast_le.mpr (Nat.le_pow (by decide : 0 < 3))
  have q := (mul_le_mul (pow_le_pow_left₀ (by positivity) u (period B))
    (a.trans (base_upper g.1 w)) (Nat.cast_nonneg _) (by positivity)).trans_eq
    (show (V n / base B n) ^ period B * base B n ^ period B = V n ^ period B by
      rw [div_pow,div_mul_cancel₀ _ (by positivity)])
  unfold V at q
  exact_mod_cast q

end Pulse

end PD3
