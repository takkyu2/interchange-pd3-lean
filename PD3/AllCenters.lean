module

public import Toth34.SumOsc
public import Toth34.Volume

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j r H : ℕ} (C : Chart 3 N G)


variable {R : ℕ} (O : Finset X) (f : X → ℝ)

def patchFactor (B R : ℕ) : ℝ := ((2*(R+30000*B)+1:ℕ):ℝ)^3

theorem pf (B R : ℕ) : 1 ≤ patchFactor B R :=
  one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2*(R+30000*B)+1 by omega))

include C in
theorem all_patches (b : 0 < B) (j R : ℕ) :
    ∑ x, patch G B R O f x j ≤
      (patchFactor B R * ((B:ℝ)^j)^3) * G.energy O f := by
  unfold patch Grid.charge Ground.energy
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro e _
  rw [← sum_mul,hits_sum]
  apply mul_le_mul_of_nonneg_right _ (e.cost_nonneg _ _)
  have m : (univ.filter fun x => G.dist x e.x ≤ R+30000*B*B^j) ⊆
      ball G e.x (R+30000*B*B^j) :=
    fun x hx => mem_ball.mpr (by rw [C.symm]; exact (mem_filter.mp hx).2)
  have y : 2*(R+30000*B*B^j)+1 ≤ (2*(R+30000*B)+1)*B^j := by
    have a := Nat.le_mul_of_pos_right R (pow_pos b j)
    nlinarith [pow_pos b j]
  unfold patchFactor
  rw [← mul_pow]
  exact_mod_cast (card_le_card m).trans ((C.ball_card _ _).trans (Nat.pow_le_pow_left y 3))

include C in
omit [DecidableEq X] in
theorem room_for_decay (g : RangeOK B N J) (h : j ≤ J) :
    ((B:ℝ)^j)^3 * (32^(J-j))^2 ≤ vol X := by
  have k : B^j*B^(J-j) ≤ N := by rw [← pow_add,Nat.add_sub_of_le h]; exact g.large
  have p : (32^(J-j))^2 ≤ (B^(J-j))^3 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    refine (Nat.pow_le_pow_left (show 32^2 ≤ B by linarith [g.base]) _).trans ?_
    exact Nat.le_pow (by decide)
  rw [C.vol_eq]
  exact_mod_cast (Nat.mul_le_mul_left ((B^j)^3) p).trans
    (by rw [← mul_pow]; exact Nat.pow_le_pow_left k 3)

include C in
theorem patch_abs (g : RangeOK B N J) (h : j ≤ J) (R : ℕ) :
    (∑ x, Real.sqrt (patch G B R O f x j)) * 32^(J-j) ≤
      vol X * patchFactor B R * Real.sqrt (G.energy O f) := by
  have b : 0 < B := by linarith [g.base]
  have u := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ))
    (fun x => Real.sqrt (patch G B R O f x j))
  have nn (x : X) : 0 ≤ patch G B R O f x j := charge_nonneg ..
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,
    Real.sq_sqrt (nn _)] at u
  have t := all_patches C O f b j R
  have z := room_for_decay C g h
  have v : 0 ≤ vol X := Nat.cast_nonneg _
  have e := G.nonneg O f
  have k := pf B R
  have p := zero_le_one.trans k
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt e]
  calc
    _ ≤ (vol X * (patchFactor B R * ((B:ℝ)^j)^3 * G.energy O f)) *
        (32^(J-j))^2 :=
      mul_le_mul_of_nonneg_right (u.trans (mul_le_mul_of_nonneg_left t v)) (by positivity)
    _ = (vol X * patchFactor B R * G.energy O f) * (((B:ℝ)^j)^3 * (32^(J-j))^2) := by ring
    _ ≤ (vol X * patchFactor B R * G.energy O f) * (vol X * patchFactor B R) :=
      mul_le_mul_of_nonneg_left (z.trans (le_mul_of_one_le_right v k)) (by positivity)
    _ = _ := by ring


theorem rev_sum (J : ℕ) :
    ∑ j ∈ range (J+1), (1/2:ℝ)^(J-j) ≤ 2 := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ,Nat.sub_self,pow_zero]
    have e : ∑ j ∈ range (J+1), (1/2:ℝ)^(J+1-j) =
        (∑ j ∈ range (J+1), (1/2:ℝ)^(J-j))*(1/2) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      rw [show J+1-j = J-j+1 by have := mem_range.mp hj; omega,pow_succ]
    rw [e]
    linarith

def oscFactor (B R : ℕ) := 2 * pathFactor B * patchFactor B R

theorem oscFactor_nn (B R : ℕ) : 0 ≤ oscFactor B R := by
  unfold oscFactor pathFactor patchFactor
  positivity

include C in
theorem full_osc (g : RangeOK B N J) (R : ℕ) :
    ∑ x, osc G B J R O f x ≤
      oscFactor B R * vol X / 16^J * Real.sqrt (G.energy O f) := by
  let A := vol X * patchFactor B R * Real.sqrt (G.energy O f)
  have av : 0 ≤ A := by unfold A vol patchFactor; positivity
  have p : 0 ≤ pathFactor B := by unfold pathFactor; positivity
  have h (j) (hj : j ∈ range (J+1)) :
      ∑ x, fluct G B R O f x j ≤ (pathFactor B*A/16^J)*(1/2:ℝ)^(J-j) := by
    have h := Nat.le_of_lt_succ (mem_range.mp hj)
    have e := patch_abs C O f g h R
    rw [← le_div_iff₀ (by positivity)] at e
    unfold fluct
    rw [← mul_sum,← mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e
      (by positivity : (0:ℝ) ≤ (1/16)^j)) p).trans_eq ?_
    change pathFactor B * ((1/16)^j*(A/32^(J-j))) = _
    rw [show (16:ℝ)^J = 16^j * 16^(J-j) by rw [← pow_add,Nat.add_sub_of_le h],
      show (32:ℝ)^(J-j) = 16^(J-j)*2^(J-j) by rw [← mul_pow]; norm_num,div_pow,div_pow,
      one_pow,one_pow]
    ring
  unfold osc
  rw [sum_comm]
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (rev_sum J) (by positivity :
    0 ≤ pathFactor B*A/16^J)).trans_eq (by unfold A oscFactor; ring)

omit [Fintype X] in
theorem one_osc (B J R : ℕ) (x : X) :
    osc G B J R O f x ≤ 2*pathFactor B * Real.sqrt (G.energy O f) := by
  have e (j : ℕ) : patch G B R O f x j ≤ G.energy O f := by
    unfold patch Grid.charge Ground.energy
    exact sum_le_sum fun _ _ => mul_le_of_le_one_left (Bond.cost_nonneg ..) (ind_mem _).2
  have p : 0 ≤ pathFactor B := by unfold pathFactor; positivity
  refine le_trans (b := ∑ j ∈ range (J+1),
    pathFactor B*((1/16:ℝ)^j*Real.sqrt (G.energy O f))) ?_ ?_
  · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (e j)) (by positivity)) p
  rw [← mul_sum,← sum_mul,← mul_assoc,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (geometric_le (by norm_num) (by norm_num) _) p) (Real.sqrt_nonneg _)

end Gap

end PD3
