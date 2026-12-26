module

public import PD3.ScheduleGap

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)


open Canopy Alarm Real
variable {B k R : ℕ} {t u : ℝ}

theorem time_price (a : 4096 ≤ t) (b : 2*(priceFactor B:ℝ) ≤ t) (e : (R:ℝ) = t^111) :
    priceFactor B * (R:ℝ)^3 * ((1/t)^90)^6 ≤ 1/2 := by
  have p : 0 < t := by linarith
  have m := b.trans (power_ge a (by decide : 0 < 207))
  rw [e,← pow_mul (1/t),div_pow,one_pow]
  field_simp
  calc
    _ = 2*(priceFactor B:ℝ)*t^333 := by ring
    _ ≤ t^207*t^333 := mul_le_mul_of_nonneg_right m (by positivity)
    _ = t^(90*6) := (pow_add t 207 333).symm

def duration (R : ℕ) := exp (-(R:ℝ)/4)

theorem local_price (a : 65536 ≤ t) (e : (R:ℝ) = t^111)
    (m : ℕ) (u : (m:ℝ) ≤ 12*t) :
    localRate R (2*duration R) ≤ ((1/t)^1000)^m := by
  have p : 0 < t := by linarith
  have g : 4096 ≤ t := by linarith
  have h := power_ge g (by decide : 0 < 111)
  have k : 2*(t^111+16)+1 ≤ t^112 := by
    rw [pow_succ]
    nlinarith only [a,h,mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ t^111)]
  have c : (2*(t^111+16)+1)^3*17 ≤ t^337 := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) k 3) (by linarith : (17:ℝ) ≤ t)
      (by norm_num) (by positivity)).trans_eq ?_
    ring
  have w : (↑(337+1000*m:ℕ):ℝ)*t ≤ t^111/4 := by
    have y := mul_le_mul_of_nonneg_right (a.trans (power_ge g (by decide : 0 < 109)))
      (sq_nonneg t)
    rw [show t^109*t^2 = t^111 by ring] at y
    push_cast
    nlinarith only [a,y,mul_le_mul_of_nonneg_right u p.le,
      mul_le_mul_of_nonneg_right a p.le,p]
  have f : t^(337+1000*m) ≤ exp (t^111/4) := by
    refine (pow_le_pow_left₀ p.le (by linarith [add_one_le_exp t] : t ≤ exp t) _).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    exact w
  rw [localRate,duration,e,show -(t^111)/4 = -(t^111/4) by ring,exp_neg,← pow_mul,div_pow,one_pow]
  rw [show (exp (t^111/4))⁻¹ + 8*(2*(exp (t^111/4))⁻¹) = 17*(exp (t^111/4))⁻¹ by ring,
    ← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity),one_mul]
  rw [pow_add] at f
  exact (mul_le_mul_of_nonneg_right c (by positivity)).trans f

theorem cost_bound (hb : 8^111 ≤ B) (a : 65536 ≤ t)
    (b : 2*(priceFactor B:ℝ) ≤ t) (y : 2048*(B:ℝ)^110 ≤ t)
    (z : t = (B:ℝ)^k) (l : 8*t^110 ≤ u) (v : u ≤ 8*((B:ℝ)*t)^110) :
    Costs B (111*k) t u (duration (B^(111*k))) := by
  have g : 4096 ≤ t := by linarith
  have p : 0 < t := by linarith
  have e : ((B^(111*k):ℕ):ℝ) = t^111 := by rw [z,Nat.cast_pow,mul_comm 111,pow_mul]
  refine ⟨by linarith,exp_pos _,?_,?_,time_price g b e,local_price a e _ ?_⟩
  · have d : duration (B^(111*k)) ≤ 1 := exp_le_one_iff.mpr (by
      rw [e]; exact div_nonpos_of_nonpos_of_nonneg (by simp [p.le]) (by norm_num))
    linarith [power_ge g (by decide : 0 < 110)]
  · rw [e,pow_succ' t 110]
    rw [mul_pow] at v
    linarith only [v,mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ t^110)]
  have h : (2:ℝ)^(111*k) ≤ t := by
    rw [z,pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast ((Nat.pow_le_pow_left (by decide : 2 ≤ 8) 111).trans hb)) _
  push_cast
  rw [pow_succ]
  linarith only [h]


/-- Adapt the original bootstrap constants to a prescribed time. A single
base works for all times in a half-line. No volume has been selected yet. -/
theorem adapt (hb : 100000 ≤ B) (hc : Ample B) (hd : 8^111 ≤ B) :
    ∀ᶠ s : ℝ in atTop, ∃ (P : Profile B) (t d : ℝ),
      8*P.s.u ≤ s ∧ P.a.δ = 1/t^104 ∧ Costs B P.n t s d := by
  let A := 2*(branching B : ℝ)^2
  let c := max (max (max (65536:ℝ) (budget B 0)) (max A (windowCount B * A)))
    (max (2*(priceFactor B:ℝ)) (2048*(B:ℝ)^110))
  have bp : 1 < (B:ℝ) := by exact_mod_cast (by omega : 1 < B)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt c bp
  filter_upwards [eventually_ge_atTop (8*((B:ℝ)^110)^m)] with s hs
  have b : 1 < (B:ℝ)^110 := one_lt_pow₀ bp (by decide)
  obtain ⟨k,l,v⟩ := exists_nat_pow_near
    (show 1 ≤ s/8 by linarith [one_le_pow₀ b.le (n := m)]) b
  have mk : m ≤ k := by
    by_contra! bad
    linarith only [pow_le_pow_right₀ b.le (show k+1 ≤ m from bad),v,hs]
  let t := (B:ℝ)^k
  have h : c ≤ t := hm.le.trans (pow_le_pow_right₀ bp.le mk)
  simp only [c,max_le_iff] at h
  have ht : 4096 ≤ t := by linarith [h.1.1.1]
  have tp : 0 < t := by linarith
  obtain ⟨a,pa,da⟩ := choose_levels ht
  let R := B^(111*k)
  have r : (R:ℝ) = t^111 := by
    unfold R t; rw [Nat.cast_pow,mul_comm 111,pow_mul]
  have u : 512*t^110 ≤ (R:ℝ) := by
    rw [r,pow_succ' t 110]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  let H : Horizon := ⟨t^110,R,t^2,1/t^110,by positivity,by positivity,by positivity,u⟩
  have i : intensity B a.p ≤ 1/2 := by rw [pa]; exact intense ht h.1.2.1
  have z : risk B H.R a.p ≤ H.ε := by rw [pa]; exact risk_small ht h.1.2.2 r
  have e : H.error ≤ a.δ/8 := by rw [da]; exact total_error ht
  let P : Profile B := ⟨a,H,111*k,hc,rfl,pay hd h.1.1.2 rfl,i,z,e⟩
  have eq : ((B:ℝ)^110)^k = t^110 := by unfold t; rw [← pow_mul,mul_comm,pow_mul]
  rw [eq] at l
  rw [pow_succ',eq,← mul_pow] at v
  have lower : 8*t^110 ≤ s := by linarith only [l]
  exact ⟨P,t,duration R,lower,da,cost_bound hd h.1.1.1 h.2.1 h.2.2 rfl lower
    (by linarith only [v])⟩

end Gap

end PD3
