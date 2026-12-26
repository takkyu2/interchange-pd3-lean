module

public import PD3.WorkingScale
public import PD3.WindEstimate

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Grid Gap Gap.Canopy Pulse
namespace MarkedCurrent

variable {B W J n m r k : ℕ} {s d t a : ℝ}

def slow (B W n : ℕ) := (2:ℝ)^depth B W n

theorem slow_top (b : 1 < B) (w : 0 < W) :
    Tendsto (slow B W) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp (depth_top b w)

theorem slow_le (b : 1 < B) (w : 0 < W) (n : ℕ) (k : ℕ) :
    slow B (k*W) n ^ k ≤ slow B W n ∧ slow B W n ≤ Gap.span B W n := by
  constructor
  · unfold slow
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    exact (Nat.le_div_iff_mul_le w).mpr (by rw [mul_assoc]; exact Nat.div_mul_le_self ..)
  unfold slow Gap.span
  exact_mod_cast Nat.pow_le_pow_left b (depth B W n)

theorem slow_dominates (g : RangeOK B (side n) (level B n)) (w : 0 < W)
    (u : 1 ≤ depth B W n) :
    V n ≤ slow B W n ^ (B*(8*W+8)) := by
  have t := level_up B n w
  have a : 4*(level B n+2) ≤ depth B W n * (8*W+8) := by
    nlinarith only [t,u,Nat.mul_le_mul_left W u]
  have p := Nat.mul_le_mul_left B a
  rw [mul_left_comm B (depth ..)] at p
  have e := (Nat.le_mul_of_pos_left (volumeN n) (Nat.succ_pos (level B n))).trans
    ((volume_pow g).trans (Nat.pow_le_pow_right (by decide : 0 < 2) p))
  unfold slow V
  rw [← pow_mul]
  exact_mod_cast e

theorem slow_fit (g : RangeOK B (side n) (level B n)) (w : 12 ≤ W)
    (q : 0 < k) (v : 2 ≤ Gap.span B W n) :
    2*slow B (k*W) n < side n ∧
    (localCut B W n:ℝ)*slow B (k*W) n < side n ∧
    (localCut B W n:ℝ) ≤ side n := by
  have b : 1 < B := by linarith [g.base]
  have z : 1 ≤ slow B (k*W) n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have y := slow_le b (show 0 < W by omega) n k
  have u := (le_self_pow₀ z q.ne').trans (y.1.trans y.2)
  let r := (Gap.span B W n:ℝ)
  have p : 2 ≤ r := by unfold r; exact_mod_cast v
  have d : r^11 ≤ side n := by unfold r; exact_mod_cast fit_span g (W := W) (r := 11) (by omega)
  have e : r^10 < side n :=
    (pow_lt_pow_right₀ (by linarith : 1 < r) (by decide : 10 < 11)).trans_le d
  have i : (localCut B W n:ℝ) = r^9 := by rw [localCut,Nat.cast_pow]
  rw [i]
  have l : (1:ℝ) ≤ r := by linarith
  refine ⟨?_,?_,(pow_le_pow_right₀ l (by decide : 9 ≤ 11)).trans d⟩
  · refine lt_of_le_of_lt (mul_le_mul p u (by positivity) (by linarith)) ?_
    rw [← _root_.sq]
    exact (pow_le_pow_right₀ l (by decide : 2 ≤ 10)).trans_lt e
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left u (pow_nonneg (by linarith : 0 ≤ r) 9)) ?_
  exact (pow_succ r 9).symm.le.trans_lt e

theorem slow_residue (b : 1 < B) (w : 0 < W) (n r : ℕ) (d t s : ℝ)
    (a₀ : 1 ≤ a) (z : a^16 ≤ slow B W n) (p : ceiling B r s d ≤ a^4)
    (q : t^103 ≤ a^4) :
    residue B W r s d t n ≤ 3/a^6 := by
  have u : 0 < a := by linarith
  have v : 0 < slow B W n := by unfold slow; positivity
  have h : penalty B r (depth B W n) s d ≤ 1/a^6 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    change ceiling B r s d / slow B W n ≤ _
    rw [div_pow,one_pow,← pow_mul,div_le_div_iff₀ v (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ a^(6*2))).trans
      ((pow_add a 4 (6*2)).symm.le.trans z)
  have y : t^103*(1/2:ℝ)^(depth B W n) ≤ 1/a^6 := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
    change t^103 / slow B W n ≤ _
    rw [div_le_div_iff₀ v (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ a^6)).trans
      ((pow_add a 4 6).symm.le.trans ((pow_le_pow_right₀ a₀ (by decide : 4+6 ≤ 16)).trans z))
  have m : 1/(Gap.span B W n:ℝ) ≤ 1/a^6 := one_div_le_one_div_of_le (by positivity)
    ((pow_le_pow_right₀ a₀ (by decide : 6 ≤ 16)).trans (z.trans (slow_le b w n 16).2))
  unfold Gap.residue
  rw [show (3:ℝ)/a^6 = 1/a^6+1/a^6+1/a^6 by ring]
  exact add_le_add (add_le_add h y) m

variable {C : ℕ}

theorem scope (b : 100000 ≤ B) (g : RangeOK B (side n) (level B n))
    (h : 1 ≤ depth B 100 n) (v : 2 ≤ base B n) (e : period B ≤ W)
    (c : RangeOK C (side n) (level C n)) (u : 1 ≤ a)
    (z : a^16 ≤ slow C W n) :
    a^16 ≤ base B n ∧ (side n:ℝ) ≤ Pulse.window B n ∧
    8*((Pulse.window B n:ℝ)+1)/V n + 205/base B n ≤ 221/a^6 := by
  have cp : 1 < C := by linarith [c.base]
  have w : 0 < W := by linarith [big_period b]
  have p : 0 < period B := by linarith [big_period b]
  have l : (side n:ℝ) ≤ V n := by
    unfold V volumeN
    exact_mod_cast Nat.le_pow (by decide : 0 < 3)
  have x : a^16 ≤ base B n := by
    have q := z.trans (slow_le cp w n 16).2
    have y : (a^16)^period B ≤ base B n ^ period B :=
      (pow_le_pow_left₀ (by positivity) q _).trans ((show (Gap.span C W n:ℝ)^period B ≤ side n
        by exact_mod_cast fit_span c e).trans (l.trans (base_upper g h)))
    exact le_of_pow_le_pow_left₀ p.ne' (base_pos ..).le y
  have d := (base_powers g).2.2.2
  obtain ⟨α,β,_⟩ := window_pre v d
  have i : 1 ≤ base B n := by linarith
  have j : 0 < base B n := base_pos ..
  have y : (side n:ℝ) ≤ Pulse.window B n := by
    apply le_trans _ β
    have k : base B n^11 ≤ (side n:ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Nat.cast_nonneg _)
      rw [← pow_mul]
      simpa [V,volumeN] using ((pow_le_pow_right₀ i (by decide : 11*3 ≤ 1000)).trans d)
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (side n))).trans
      (by rw [← _root_.sq]; unfold V volumeN; rw [Nat.cast_pow]
          exact pow_le_pow_right₀ (i.trans ((le_self_pow₀ i (by decide : (11:ℕ) ≠ 0)).trans k))
            (by decide))
  refine ⟨x,y,?_⟩
  have q : ((Pulse.window B n:ℝ)+1) ≤ 2 * (V n / base B n) := by
    have f := (room_floor v d (j := 10) (by decide)).2
    have h : (Pulse.window B n:ℝ) ≤ V n / base B n := by
      simpa only [pow_one,Pulse.window] using f.trans (ratio i (V_pos n).le (i := 1) (by decide : 1 ≤ 10))
    linarith
  have d₁ : 8*((Pulse.window B n:ℝ)+1)/V n ≤ 16/base B n := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 8))
      (V_pos n).le).trans_eq ?_
    have := V_pos n
    field_simp
    ring
  refine (add_le_add d₁ (le_refl (205/base B n))).trans ?_
  rw [← add_div]
  norm_num
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    ((pow_le_pow_right₀ u (by decide : 6 ≤ 16)).trans x)

theorem fixed (b : 100000 ≤ B) (c : 100000 ≤ C) (w : 12 ≤ W)
    (u : 5*period B ≤ W) (y : 2^W ≤ C) (R : Profile B) (P : Profile C)
    (dt : P.a.δ = 1/t^104) (costs : Costs C P.n t s d) (hs : 8*P.s.u ≤ s) :
    ∀ᶠ n in atTop, let z := slow C (16*W) n; V n ≤ z ^ (C*(8*(16*W)+8)) ∧
      localCut C W n ≤ Pulse.window B n ∧ 2*z < side n ∧
      (localCut C W n:ℝ)*z < side n ∧
      aggregate s n (Pulse.window B n) (localCut C W n) (205/base B n) ≤ 230/z^6 := by
  have h := slow_top (B := C) (W := 16*W) (by omega) (by omega)
  have v : 0 < period B := by linarith [big_period b]
  have x := moving_bound c (by omega : 10 ≤ W) y v u P dt costs hs
  have z₀ := (window_scale b R.a).2.2 (2:ℕ)
  filter_upwards [x,z₀,level_ok b R.a,level_ok c P.a,
    (depth_top (B := C) (W := 16*W) (by omega) (by omega)).eventually (eventually_ge_atTop 1),
    (depth_top (B := B) (W := 100) (by omega) (by omega)).eventually (eventually_ge_atTop 1),
    (base_top (B := B) (by omega)).eventually (eventually_ge_atTop 2),
    (span_top (B := C) (W := W) (by omega) (by omega)).eventually (eventually_ge_atTop 2),
    h.eventually (eventually_ge_atTop 1),h.eventually (eventually_ge_atTop (ceiling C P.n s d)),
    h.eventually (eventually_ge_atTop (t^103))] with n f a g k m l i j nn sp tp
  have e := slow_le (B := C) (by omega) (W := W) (by omega) n 16
  obtain ⟨α,β,γ⟩ := slow_fit k.1 w (k := 16) (by decide) j
  obtain ⟨_,r,q⟩ := scope b g.1 l i (by omega : period B ≤ W) k.1 nn e.1
  have o := le_self_pow₀ nn (by decide : (4:ℕ) ≠ 0)
  have z := slow_residue (B := C) (by omega) (W := W) (by omega) n P.n d t s nn e.1
    (sp.trans o) (tp.trans o)
  refine ⟨slow_dominates k.1 (by omega) m,by exact_mod_cast γ.trans r,α,β,?_⟩
  unfold aggregate
  refine (add_le_add q (mul_le_mul_of_nonneg_left ((f _ a).trans z)
    (by norm_num : (0:ℝ) ≤ 3))).trans_eq ?_
  ring

end MarkedCurrent

end PD3
