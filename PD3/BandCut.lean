module

public import PD3.BandRange

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Probe Current.Resol Real
variable {a x y z v ε γ K : ℝ} {i j h : ℤ} {A H O r : ℕ}

variable {ρ L q : ℝ} {U : ℕ}
variable (g : 1000 ≤ a) (e : (A:ℝ) = a)
include g e

theorem small_cut : ((limitCut (A^80)):ℝ) ≤ a^249 := by
  have b : 2 ≤ a := le_trans (by norm_num) g
  have t := Size.two b
  have l := Size.one b
  unfold limitCut
  push_cast
  rw [e]
  have h := (((t.mul (t.mul (Size.of_nat b 80))).add l).pow 3).up
    (show ((max (1+(1+(↑(80:ℕ):ℤ))) 0+1)*↑(3:ℕ)) ≤ ↑(249:ℕ) by decide)
  simpa only [zpow_natCast] using h.le

theorem small_width :
    32 * (↑(2*A^80+1:ℕ) : ℝ) ≤ a^82 := by
  have j : 1 ≤ a := le_trans (by norm_num) g
  push_cast
  rw [e,show 82 = 2+80 from rfl,pow_add]
  have k : 96 ≤ a^2 := by nlinarith only [g]
  have t := one_le_pow₀ (n := 80) j
  linarith only [t,mul_le_mul_of_nonneg_right k (zero_le_one.trans t)]

def topCut (v a : ℝ) := ⌈v/a^82⌉₊

theorem topCut_bounds (h : a^400 ≤ v) (c : L ≤ a) :
    limitCut (A^80) ≤ topCut v a ∧
    (topCut v a:ℝ) * (↑(2*A^80+1:ℕ) : ℝ) ≤ v/16 ∧
    (topCut v a:ℝ) * L ≤ v/2 := by
  have j : 1 ≤ a := le_trans (by norm_num) g
  have r := zero_lt_one.trans_le j
  have l : ((limitCut (A^80)):ℝ) ≤ v/a^82 := by
    rw [le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_right (small_cut g e) (by positivity : 0 ≤ a^82)).trans
    rw [← pow_add]
    exact (pow_le_pow_right₀ j (by decide)).trans h
  have f : 1 ≤ v/a^82 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_pow_right₀ j (by decide)).trans h
  have u : (topCut v a:ℝ) ≤ 2*(v/a^82) := by
    unfold topCut
    linarith only [f,Nat.ceil_lt_add_one (zero_le_one.trans f)]
  have w : (topCut v a:ℝ) * a^82 ≤ 2*v := by
    rw [← mul_div_assoc] at u
    exact (le_div_iff₀ (by positivity)).mp u
  have b : 4*L ≤ a^82 := by
    exact (show 4*L ≤ a^2 by nlinarith only [g,c]).trans
      (pow_le_pow_right₀ j (by decide))
  have k := Nat.cast_nonneg (α := ℝ) (topCut v a)
  refine ⟨Nat.cast_le.mp (l.trans (Nat.le_ceil _)),?_,?_⟩
  · linarith only [w,mul_le_mul_of_nonneg_left (small_width g e) k]
  · linarith only [w,mul_le_mul_of_nonneg_left b k]


omit e in
theorem miss_small (h : a^400 ≤ ρ*v) (p : 0 ≤ ρ) :
    a ≤ ρ * (topCut v a:ℝ) := by
  have j : 1 ≤ a := le_trans (by norm_num) g
  have y := zero_lt_one.trans_le j
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) p)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [← pow_succ']
  exact (pow_le_pow_right₀ j (by decide)).trans h

theorem mass_estimate (cut : limitCut (A^80) ≤ U) (z : a ≤ ρ*(U:ℝ))
    (cost : Size a x 1) (fail : Size a y (-100)) (jump : Size a L (-100))
    (loss : Size a (exp (-q)) (-100)) (l : q ≤ a)
    (ret : torusTail 3 s (limitCut (A^80)) n - torusTail 3 s U n ≤
        4*(8*x/(↑(A^80:ℕ):ℝ) + y + L)) :
    Size a (residual s ρ n (limitCut (A^80)) U) (-74) := by
  have b := cost.1
  have t := Size.small b (show (0:ℝ) ≤ 8 by norm_num) (le_trans (by norm_num) g)
  have f := Size.small b (show (0:ℝ) ≤ 4 by norm_num) (le_trans (by norm_num) g)
  have w : Size a (↑(A^80:ℕ):ℝ)⁻¹ (-80) := by
    apply Size.inv b
    push_cast
    rw [e]
    change a^(↑(80:ℕ) : ℤ) ≤ _
    rw [zpow_natCast]
  have u := (f.mul ((((t.mul cost).div w).add fail).add jump)).add loss
  refine (u.up (j := -74) (by decide)).smaller ?_ ?_
  · exact add_nonneg (sub_nonneg.mpr (tail_anti s n cut)) (exp_pos _).le
  · exact add_le_add ret (exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (l.trans z)))


end CurrentBand
end Gap

end PD3
