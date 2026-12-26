module

public import PD3.BandAux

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

open Canopy Wind
variable {B k J : ℕ} {δ u : ℝ}

open Probe.Layout
variable {ρ : ℝ}

variable {j M : ℕ}

theorem uniform_beyond {F : ℕ → Prop} {e : ℕ} (u : 0 < e) (h : ∀ᶠ n in atTop, F n) :
    ∀ᶠ A : ℕ in atTop, ∀ n : ℕ, (A:ℝ)^e ≤ sideR n → F n := by
  obtain ⟨N,b⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (N+3)] with A x
  intro n v
  have a : 1 ≤ (A:ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
  have l : A ≤ side n := Nat.cast_le (α := ℝ) |>.mp ((le_self_pow₀ a u.ne').trans v)
  unfold side at l
  exact b n (by omega)

theorem ceil_room (q : ℕ) :
    ∀ᶠ n in atTop, ((⌈logSide n ^ q⌉₊:ℕ):ℝ)^401 ≤ sideR n ∧
      ((⌈logSide n ^ q⌉₊:ℕ):ℝ)^400 ≤ logSide n ^ ((q+1)*400) := by
  have e := ((slow_log.pow q).add (slow_const 1)).pow 401
  filter_upwards [e.lt_side,logSide_top.eventually (eventually_ge_atTop 2)] with n b h
  have r := one_le_pow₀ (show 1 ≤ logSide n by linarith) (n := q)
  have a := (Nat.ceil_lt_add_one (zero_le_one.trans r)).le
  have c : ((⌈logSide n ^ q⌉₊:ℕ):ℝ) ≤ logSide n^(q+1) := by
    rw [pow_succ]
    nlinarith only [h,a,r]
  exact ⟨(pow_le_pow_left₀ (Nat.cast_nonneg _) a _).trans ((le_abs_self _).trans b.le),
    by rw [pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) c _⟩

theorem sup_cut (q : ℕ) :
    ∀ᶠ n in atTop, ∀ A : ℕ, (A:ℝ)^401 ≤ sideR n →
    ∀ p : ℝ, logSide n ^ ((q+1)*400) ≤ p → (A:ℝ)^400 ≤ p →
    ∃ B : ℕ, A ≤ B ∧ logSide n ^ q ≤ B ∧ (B:ℝ)^401 ≤ sideR n ∧ (B:ℝ)^400 ≤ p := by
  filter_upwards [ceil_room q] with n h
  intro A f p r t
  rcases le_total A ⌈logSide n^q⌉₊ with u|u
  · exact ⟨_,u,Nat.le_ceil _,h.1,h.2.trans r⟩
  exact ⟨A,le_rfl,(Nat.le_ceil _).trans (Nat.cast_le.mpr u),f,t⟩


theorem cut_250 (h : 1000 ≤ (A:ℝ)) : (markCut A:ℝ) ≤ (A:ℝ)^250 :=
  (small_cut h (A := A) rfl).trans (pow_le_pow_right₀ (by linarith) (by decide))

theorem inv_power (b : x ≤ y) (a : 0 < x) (l : ℕ) :
    y^(-(l:ℤ)) ≤ x^(-(l:ℤ)) := by
  rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast]
  simpa only [one_div] using one_div_le_one_div_of_le (pow_pos a l)
    (pow_le_pow_left₀ a.le b l)

/-- Uniform in arbitrarily large tori. The logarithmic condition now only
concerns the expected number of pins, not the truncation scale. -/
theorem small_residual :
    ∀ᶠ s : ℝ in atTop, ∃ q : ℕ, ∀ᶠ A : ℕ in atTop, ∀ n : ℕ, (A:ℝ)^401 ≤ sideR n →
      ∀ ρ : ℝ, 0 ≤ ρ → logSide n ^ q ≤ ρ*V n → (A:ℝ)^400 ≤ ρ*V n →
      ∃ U, markCut A ≤ U ∧ residual s ρ n (markCut A) U ≤ (A:ℝ)^(-69:ℤ) := by
  filter_upwards [eventually_gt_atTop 0,limit_mass,residual_bound] with s hs y t
  obtain ⟨q,v⟩ := t
  refine ⟨(q+1)*400,?_⟩
  filter_upwards [y,eventually_ge_atTop 1000,uniform_beyond (by decide : 0 < (401:ℕ))
    (v.and (sup_cut q)),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*jumpExp s))] with A l h d f
  intro n c ρ p u w
  obtain ⟨v₀,r⟩ := d n c
  obtain ⟨B,a,e,t,b⟩ := r A c (ρ*V n) u w
  obtain ⟨bc,res⟩ := v₀ B e t
  refine ⟨upper n B,(cut_mono a).trans bc,?_⟩
  have ah : (1000:ℝ) ≤ A := by exact_mod_cast h
  have j := (Nat.cast_le (α := ℝ)).mpr a
  have z := zero_lt_one.trans_le (show 1 ≤ (A:ℝ) by linarith only [ah])
  have r₀ := abs_le.mp (cut_close hs ah c (cut_250 ah) f)
  have r₁ := abs_le.mp (cut_close hs (ah.trans j) t (cut_250 (ah.trans j)) (f.trans j))
  have m : (B:ℝ)^(-74:ℤ) ≤ (A:ℝ)^(-74:ℤ) := inv_power j z 74
  have i : (A:ℝ)^(-74:ℤ) ≤ (A:ℝ)^(-70:ℤ) :=
    zpow_le_zpow_right₀ (by linarith) (by decide)
  have x : 4 * (A:ℝ)^(-70:ℤ) ≤ (A:ℝ)^(-69:ℤ) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (show 4 ≤ (A:ℝ) by linarith) (by positivity :
      0 ≤ (A:ℝ)^(-70:ℤ))).trans_eq (zpow_add_one₀ z.ne' _).symm
  have g := res ρ p b
  unfold residual at g ⊢
  linarith only [g,m,i,x,l,r₀.2,r₁.1,theta_mass s (markCut B)]


end CurrentBand
end Gap

end PD3
