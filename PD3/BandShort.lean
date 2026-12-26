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

variable (g : 1000 ≤ a) (e : (A:ℝ) = a) (t : a^400 ≤ T)
  (c : Size a K 1) (w : (T:ℝ)^3 ≤ v)
  (b : Size a (ε*v^2) (-100))
include g e t c w b

theorem nearness :
    Size a (nearPrice v K ε * rateVolume (T+A^3)) (-90) ∧
    Size a (v*farPrice v K ε) (-96) := by
  have j : 1 ≤ (T:ℝ) := (one_le_pow₀ c.base).trans t
  have u : 0 < (T:ℝ)^3 := pow_pos (zero_lt_one.trans_le j) _
  have k := ((Size.one c.1).add c).pow 2
  have f := Size.small c.1 (show (0:ℝ) ≤ 4 by norm_num) (le_trans (by norm_num) g)
  have h := (width_bounds g e t).2
  rw [sq v,← mul_assoc] at b
  have l := Size.restore (one_le_pow₀ j) w b
  constructor
  · have z := (f.mul k).mul (l.mul h)
    rw [mul_assoc (ε*v),mul_div_cancel₀ _ u.ne'] at z
    rw [show nearPrice v K ε * rateVolume (T+A^3) =
      4 * (1+K)^2 * (ε*v*rateVolume (T+A^3)) by unfold nearPrice; ring]
    exact z.up (by decide)
  · rw [show v*farPrice v K ε = (1+K)^2*(ε*v*v) by unfold farPrice; ring]
    exact (k.mul b).up (by decide)

theorem short_trace (r₀ : (r:ℝ) ≤ a) (l : Size a x (-49)) :
    Size a (tagPrice K T r (A^3) (horizon A) (rateVolume (T+A^3)*x)) (-31) ∧
    Size a (slopePrice v K (Probe.rate A) ε T (A^3) (horizon A)
      (rateVolume (T+A^3)*x)) (-29) := by
  obtain ⟨m,p⟩ := amplitude g e t c r₀
  have q := radius_price g e
  obtain ⟨i,j⟩ := nearness g e t c w b
  have y := Size.zero c.1 (-90)
  have y' : Size a (0 * rateVolume (T+A^3)) (-90) := by rwa [zero_mul]
  have k := Size.two c.1
  exact ⟨local_product g e t q m y' l,
    ((k.mul (local_product g e t q p i l)).add (k.mul (j.pow 2))).up (by decide)⟩

omit g e in
theorem high_discount (h : γ⁻¹ = ε) :
    Size a ((1+K)*v / γ) (-98) := by
  have j : 1 ≤ (T:ℝ) := (one_le_pow₀ c.base).trans t
  have z := (one_le_pow₀ j).trans w
  rw [sq v,← mul_assoc] at b
  have l := Size.restore le_rfl z b
  rw [mul_one] at l
  rw [div_eq_mul_inv,h,mul_assoc,mul_comm v]
  exact (((Size.one c.1).add c).mul l).up (by decide)


omit g t c w b in
theorem discount_size (l : Size a (log γ) 1) :
    Size a (log γ - log (Probe.rate A)) 3 ∧ Size a ((Probe.rate A)^2)⁻¹ 4 := by
  have u : 0 < a := zero_lt_one.trans_le l.base
  have h : log (a^2) ≤ a^2 :=
    (log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
  have m := (Size.of_nat l.1 2).smaller (log_nonneg (one_le_pow₀ l.base)) h
  rw [Probe.rate,e,one_div,log_inv,sub_neg_eq_add,← inv_pow,inv_inv]
  exact ⟨(l.add m).up (by decide),((Size.of_nat l.1 2).pow 2).up (by decide)⟩

theorem brief_size (z : Size a (log γ) 1) (h : γ⁻¹ = ε)
    (r₀ : (r:ℝ) ≤ a) (l : Size a x (-49)) :
    Size a (6 * briefPrice v K (Probe.rate A) γ ε T r (A^3) (horizon A)
      (rateVolume (T+A^3)*x)) (-14) := by
  obtain ⟨m,p⟩ := short_trace g e t c w b r₀ l
  obtain ⟨price,dep⟩ := discount_size e z
  have hd := high_discount t c w b h
  have y := Size.two c.1
  have f := Size.small c.1 (show (0:ℝ) ≤ 6 by norm_num) (le_trans (by norm_num) g)
  have early := (y.mul (hd.pow 2)).add ((y.mul (price.pow 2)).mul (p.div dep))
  exact (f.mul ((y.mul m).add (y.mul early))).up (by decide)

theorem brief_bound (z : Size a (log γ) 1) (h : γ⁻¹ = ε)
    (r₀ : (r:ℝ) ≤ a) (p : Size a x (-100)) (d : Size a y (-74))
    (u : Size a (exp (64*s-a/2)) (-100)) :
    6 * briefPrice v K (Probe.rate A) γ ε T r (A^3) (horizon A)
      (rateVolume (T+A^3)*leakPrice s A (A^3) x y) ≤ 1/a := by
  have m := (brief_size g e t c w b z h r₀ (loss_price g e p d u)).up
    (show (-14:ℤ) ≤ -1 by decide)
  simpa using m.le


end CurrentBand
end Gap

end PD3
