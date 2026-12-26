module

public import PD3.PhysicalGap
public import PD3.Growing

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)


open Canopy
variable {B W n J j r : ℕ}

def level (B n : ℕ) := Nat.log B (side n / 1000)
def depth (B W n : ℕ) := level B n / W
def span (B W n : ℕ) := B ^ depth B W n
def localCut (B W n : ℕ) := (span B W n)^9

theorem level_top (b : 1 < B) : Tendsto (level B) atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop (B^m*1000)] with n hn
  have a : B^m ≤ side n / 1000 := (Nat.le_div_iff_mul_le (by decide)).mpr (by
    unfold side; omega)
  exact (Nat.le_log_iff_pow_le b (ne_of_gt (lt_of_lt_of_le (pow_pos (by omega) _) a))).mpr a

theorem level_ok (hb : 100000 ≤ B) (a : Levels) :
    ∀ᶠ n in atTop, RangeOK B (side n) (level B n) ∧ Room a (level B n) (level B n/2) := by
  have b : 1 < B := by omega
  obtain ⟨m,h⟩ := room_large a
  filter_upwards [(level_top b).eventually (eventually_ge_atTop (2*m)),
    eventually_ge_atTop 1000] with n hn en
  refine ⟨⟨hb,?_,?_⟩,h _ hn⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide)).mp
      (Nat.pow_log_le_self B (show side n/1000 ≠ 0 by unfold side; omega))
  have e : side n < B^(level B n+1)*1000 :=
    Nat.lt_mul_of_div_lt (Nat.lt_pow_succ_log_self b _) (by decide)
  exact e.trans_eq (by ring)

theorem depth_top (b : 1 < B) (w : 0 < W) : Tendsto (depth B W) atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [(level_top b).eventually (eventually_ge_atTop (m*W))] with n hn
  exact (Nat.le_div_iff_mul_le w).mpr hn

theorem span_top (b : 1 < B) (w : 0 < W) : Tendsto (span B W) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt b).comp (depth_top b w)

theorem cut_top (b : 1 < B) (w : 0 < W) : Tendsto (localCut B W) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_pow (by decide : 0 < 9)) (span_top b w)

theorem fit_span (g : RangeOK B (side n) (level B n)) (h : r ≤ W) :
    (span B W n)^r ≤ side n := by
  unfold span depth
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right g.pos ((Nat.mul_le_mul_left _ h).trans
    (Nat.div_mul_le_self _ _))).trans g.large

theorem inv_span (b : 1 < B) (w : 0 < W) :
    Tendsto (fun n => 1/(span B W n:ℝ)) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp (span_top b w)).const_div_atTop 1

theorem cut_small (b : 100000 ≤ B) (w : 10 ≤ W) (a : Levels) :
    smallSide (localCut B W) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    (inv_span (show 1 < B by omega) (show 0 < W by omega))
  filter_upwards [level_ok b a,tendsto_atTop.1 (span_top (B := B) (by omega) (W := W) (by omega)) 1]
    with n hn e
  have p : 0 < span B W n := e
  rw [div_le_div_iff₀ (by unfold side; positivity) (by positivity),one_mul]
  unfold localCut
  exact_mod_cast fit_span hn.1 w

theorem fit_reach (b : 100000 ≤ B) (w : 10 ≤ W) (a : Levels) (r : ℕ) :
    ∀ᶠ n in atTop,
      4*reach B (B^r) (depth B W n) < side n ∧
      boxSize B r (depth B W n) ≤ localCut B W n ∧
      4*reach B (B^r) (depth B W n)+1 ≤ (span B W n)^3 := by
  let K := 4*(10*(factor B*B^r))
  have st := span_top (B := B) (by omega) (W := W) (by omega)
  filter_upwards [st.eventually (eventually_ge_atTop (K+1)), level_ok b a] with n h g
  let D := span B W n
  have p : 0 < D := by unfold D; omega
  have t : 2^depth B W n ≤ D := Nat.pow_le_pow_left (by omega) _
  have e : 4*reach B (B^r) (depth B W n)+1 ≤ D^3 := by
    calc
      _ = K*D*2^depth B W n+1 := by unfold reach width D span K; ring
      _ ≤ K*D*D + D^2 := Nat.add_le_add (Nat.mul_le_mul_left _ t) (pow_pos p _)
      _ = (K+1)*D^2 := by ring
      _ ≤ D*D^2 := Nat.mul_le_mul_right _ h
      _ = D^3 := by ring
  refine ⟨e.trans (fit_span g.1 (by omega)),?_,e⟩
  simpa [D,localCut,boxSize,← pow_mul] using Nat.pow_le_pow_left e 3


theorem level_up (B n : ℕ) (w : 0 < W) : level B n ≤ W * (depth B W n + 1) := by
  rw [depth,mul_add,mul_one]
  have e := Nat.mod_add_div (level B n) W
  have := Nat.mod_lt (level B n) w
  omega

theorem pin_bound (b : 100000 ≤ B) (w : 10 ≤ W) (b' : 2^W ≤ B) (a : Levels) (r : ℕ) :
    ∀ᶠ n in atTop, pinNumber B r (level B n) (depth B W n) a ≤ (span B W n:ℝ)^4 := by
  have st := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp
    (span_top (B := B) (by omega) (W := W) (by omega))
  filter_upwards [st.eventually (eventually_ge_atTop (multiplier a*2^W)),
    st.eventually (eventually_ge_atTop 2),fit_reach b w a r] with n k h g
  let D := (span B W n:ℝ)
  have l : 2^level B n ≤ (2:ℝ)^W*D := by
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (level_up B n (W := W) (by omega))).trans
    rw [pow_mul,pow_succ']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold D span
    exact_mod_cast Nat.pow_le_pow_left b' (depth B W n)
  have e : capacity a (level B n) ≤ D^2 := by
    rw [capacity,pow_two]
    apply (mul_le_mul_of_nonneg_left l (mult_bounds a 0).1.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right k (Nat.cast_nonneg _)
  have u : 4*(reach B (B^r) (depth B W n):ℝ)+1 ≤ D^3 := by unfold D; exact_mod_cast g.2.2
  have q : 2 ≤ D := h
  have f : D^2 ≤ D^3 := pow_le_pow_right₀ (by linarith) (by decide)
  have p : 2*D^3 ≤ D^4 := (mul_le_mul_of_nonneg_right q (by unfold D; positivity : 0 ≤ D^3)).trans_eq
    (pow_succ' D 3).symm
  unfold pinNumber
  change _ ≤ D^4
  linarith [show 0 ≤ (reach B (B^r) (depth B W n):ℝ) by positivity]

theorem constrained (g : RangeOK B (side n) (level B n)) {m M : ℕ} (p : 0 < m)
    (h : M^m * side n ≤ (volumeN n)^m) (q : 5*m ≤ W) :
    (span B W n:ℝ)^4 * M / V n ≤ 1 / (span B W n:ℝ) := by
  have y : 0 < span B W n := pow_pos g.pos _
  have a : M * (span B W n)^5 ≤ volumeN n := by
    apply le_of_pow_le_pow_left₀ p.ne' (Nat.zero_le _)
    rw [mul_pow,← pow_mul]
    exact (Nat.mul_le_mul_left _ (fit_span g q)).trans h
  rw [div_le_div_iff₀ (V_pos n) (by positivity),one_mul,mul_right_comm,← pow_succ,mul_comm]
  unfold V
  exact_mod_cast a

end Gap

end PD3
