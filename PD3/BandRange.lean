module

public import PD3.BandOrder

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

def horizon (A : ℕ) := 2*A^3+2+2*(1+2*A*limitCut (A^80))

variable (g : 1000 ≤ a)
include g

theorem horizon_size (e : (A:ℝ) = a) : Size a (horizon A) 254 := by
  have b : 2 ≤ a := le_trans (by norm_num) g
  have l := Size.one b
  have t := Size.two b
  have p := Size.small b (show 0 ≤ a by linarith) le_rfl
  unfold horizon limitCut
  push_cast
  rw [e]
  exact (((t.mul (p.pow 3)).add t).add
    (t.mul (l.add ((t.mul p).mul (((t.mul (t.mul (p.pow 80))).add l).pow 3))))).up
      (by decide)

theorem radius_price (e : (A:ℝ) = a) :
    Size a (rateVolume (2*(horizon A + 1))) 774 := by
  have c := horizon_size g e
  have t := Size.two c.1
  have l := Size.one c.1
  unfold rateVolume
  push_cast
  exact (((t.mul (t.mul (c.add l))).add l).pow 3).up (by decide)

theorem local_price (e : (A:ℝ) = a) :
    Size a (rateVolume (2*A^3+2)) 21 := by
  have b : 2 ≤ a := le_trans (by norm_num) g
  have t := Size.two b
  have p := Size.small b (show 0 ≤ a by linarith) le_rfl
  unfold rateVolume
  push_cast
  rw [e]
  exact (((t.mul ((t.mul (p.pow 3)).add t)).add (Size.one b)).pow 3).up (by decide)

theorem loss_price (e : (A:ℝ) = a) (p : Size a x (-100)) (c : Size a y (-74))
    (v : Size a (exp (64*s-a/2)) (-100)) :
    Size a (leakPrice s A (A^3) x y) (-49) := by
  have t := Size.two p.1
  unfold leakPrice
  rw [e]
  have r := Size.small p.1 (show 0 ≤ a by linarith) le_rfl
  have f := Size.small p.1 (show (0:ℝ) ≤ 4 by norm_num) (le_trans (by norm_num) g)
  exact (p.add ((local_price g e).mul (((t.mul r).mul c).add (f.mul v)))).up (by decide)

theorem range_price {l M δ L : ℝ} (r : Size a l 774) (m₀ : Size a M (-1194))
    (m₁ : Size a (x*M) 7) (d : Size a (δ*x) (-90)) (b : Size a L (-49)) :
    Size a (rangeCost x l M δ (x*L)) (-31) := by
  rw [show rangeCost x l M δ (x*L) = x*M*l*(2*M) +
      2*(x*M)*(δ*x + 4*(x*M)*L) by unfold rangeCost; ring]
  have t := Size.two r.1
  have f := Size.small r.1 (show (0:ℝ) ≤ 4 by norm_num) (le_trans (by norm_num) g)
  exact (((m₁.mul r).mul (t.mul m₀)).add
    ((t.mul m₁).mul (d.add ((f.mul m₁).mul b)))).up (by decide)


theorem width_bounds (e : (A:ℝ) = a) (t : a^400 ≤ T) :
    Size a ((T:ℝ)^3)⁻¹ (-1200) ∧
    Size a (rateVolume (T+A^3) / (T:ℝ)^3) 1 := by
  have b : 2 ≤ a := le_trans (by norm_num) g
  have j : 1 ≤ a := le_trans (by norm_num) b
  have r := (one_le_pow₀ j).trans t
  have m := (pow_le_pow_right₀ j (show 3 ≤ (400:ℕ) by decide)).trans t
  have w := (zero_lt_one.trans_le r)
  constructor
  · apply Size.inv b
    have z := pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans j) 400) t 3
    rw [← pow_mul] at z
    change a^(↑(400*3 : ℕ) : ℤ) ≤ _
    rwa [zpow_natCast]
  · unfold rateVolume
    push_cast
    rw [e]
    have y : 0 < a := zero_lt_one.trans_le j
    apply Size.small b (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < (T:ℝ)^3)]
    calc
      _ ≤ (5*(T:ℝ))^3 := by gcongr; linarith
      _ ≤ _ := by rw [mul_pow]; gcongr; linarith

theorem local_product {l M δ L : ℝ} (e : (A:ℝ) = a) (t : a^400 ≤ T)
    (r : Size a l 774) (m : Size a (M*T^3) 6)
    (d : Size a (δ*rateVolume (T+A^3)) (-90)) (b : Size a L (-49)) :
    Size a (rangeCost (rateVolume (T+A^3)) l M δ (rateVolume (T+A^3)*L)) (-31) := by
  have u : 0 < a := lt_of_lt_of_le (by norm_num) g
  have j := (show 0 < a^400 by positivity).trans_le t
  obtain ⟨w,v⟩ := width_bounds g e t
  have m₀ := m.mul w
  rw [mul_inv_cancel_right₀ (by positivity)] at m₀
  have m₁ := v.mul m
  rw [div_mul_eq_mul_div,← mul_assoc,mul_div_cancel_right₀ _ (pow_pos j 3).ne'] at m₁
  exact range_price g r (m₀.up (by decide)) (m₁.up (by decide)) d b



theorem amplitude (e : (A:ℝ) = a) (t : a^400 ≤ T)
    (c : Size a K 1) (r₀ : (r:ℝ) ≤ a) :
    Size a ((1+K)*(((2*r+1:ℕ):ℝ)/T^3)*T^3) 6 ∧
    Size a (lampPrice K (Probe.rate A) T * T^3) 6 := by
  have u : 0 < a := lt_of_lt_of_le (by norm_num) g
  have j := (show 0 < a^400 by positivity).trans_le t
  have l := Size.one c.1
  have k := l.add c
  have p := Size.small c.1 (Nat.cast_nonneg r) r₀
  have q := Size.small c.1 (show (0:ℝ) ≤ 37 by norm_num) (le_trans (by norm_num) g)
  constructor
  · rw [mul_assoc,div_mul_cancel₀ _ (pow_pos j 3).ne']
    push_cast
    exact (k.mul (((Size.two c.1).mul p).add l)).up (by decide)
  · rw [lampPrice,Probe.rate,one_div,inv_inv,e,mul_assoc,mul_right_comm _ (a^2+1),
      div_mul_cancel₀ _ (pow_pos j 3).ne']
    exact (k.mul (q.mul ((Size.of_nat c.1 2).add l))).up (by decide)


end CurrentBand
end Gap

end PD3
