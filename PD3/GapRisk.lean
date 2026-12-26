module

public import PD3.GapScales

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
variable {B W n j J : ℕ}

theorem quadratic (h : 4 ≤ j) : j^2 ≤ 2^j := by
  induction j, h using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ 2]; nlinarith

theorem volume_pow (g : RangeOK B (side n) J) :
    (J+1)*volumeN n ≤ 2^(B*(4*(J+2))) := by
  have h : 2 ≤ B := by linarith [g.base]
  have a : J+1 ≤ B^(J+2) :=
    (show J+1 ≤ 2^(J+1) from Nat.lt_two_pow_self.le).trans
      ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right g.pos (by omega)))
  have b : side n ≤ B^(J+2) := by linarith [g.diam]
  calc
    _ ≤ B^(J+2)*(B^(J+2))^3 := Nat.mul_le_mul a (Nat.pow_le_pow_left b _)
    _ = B^(4*(J+2)) := by ring
    _ ≤ (2^B)^(4*(J+2)) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = _ := (pow_mul _ _ _).symm

theorem cover_pow (b : 100000 ≤ B) (w : 0 < W) (a : Levels) :
    ∀ᶠ n in atTop, (level B n+1)*volumeN n*2^(depth B W n) ≤ 2^(2^(depth B W n)) := by
  have d := depth_top (B := B) (by omega) w
  filter_upwards [level_ok b a,d.eventually (eventually_ge_atTop (4+B*(4*(2*W+2))))]
    with n g h
  let j := depth B W n
  let J := level B n
  have p : 4 ≤ j := by unfold j; omega
  have e : J+2 ≤ (2*W+2)*j := by
    have q : J ≤ W*(j+1) := level_up _ _ w
    nlinarith [Nat.le_mul_of_pos_right W (by omega : 0 < j)]
  have f : B*(4*(J+2))+j ≤ j^2 := by
    have i := Nat.mul_le_mul_left B (Nat.mul_le_mul_left 4 e)
    have k : 4+B*(4*(2*W+2)) ≤ j := h
    nlinarith only [Nat.mul_le_mul_right j k,i,Nat.zero_le j]
  refine (Nat.mul_le_mul_right _ (volume_pow g.1)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (f.trans (quadratic p))

theorem cover_small (b : 100000 ≤ B) (w : 0 < W) (a : Levels) {D : ℝ} (d : 0 ≤ D) :
    ∀ᶠ n in atTop, failureCost (Point 3 n) (level B n) (depth B W n) D ≤
      D*(1/2:ℝ)^(depth B W n) := by
  filter_upwards [cover_pow b w a] with n h
  let j := depth B W n
  let J := level B n
  have e : ((J:ℝ)+1)*V n*(2:ℝ)^j ≤ 2^(2^j) := by
    unfold V J j; exact_mod_cast h
  rw [failureCost,vol_eq,one_div,inv_pow,inv_pow]
  calc
    _ = D*(((J:ℝ)+1)*V n / 2^(2^j)) := by unfold J j; ring
    _ ≤ D*(2^j:ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ d
      rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact e

def residue (B W r : ℕ) (s d t : ℝ) (n : ℕ) :=
  penalty B r (depth B W n) s d + t^103*(1/2:ℝ)^(depth B W n) +
    1/(span B W n:ℝ)

theorem residue_zero (b : 100000 ≤ B) (w : 0 < W) (r : ℕ) (s d t : ℝ) :
    Tendsto (residue B W r s d t) atTop (𝓝 0) := by
  have bp : 1 < B := by omega
  have k := depth_top bp w
  have p := (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp k
    ).const_div_atTop (ceiling B r s d)).sqrt
  have q := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp k).const_mul (t^103)
  have v := (p.add q).add (inv_span bp w)
  rw [Real.sqrt_zero,mul_zero,add_zero,add_zero] at v
  exact v

end Gap

end PD3
