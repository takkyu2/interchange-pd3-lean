module

public import PD3.BandMiddle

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

theorem cut_mono : Monotone markCut := by
  intro a b h
  unfold markCut limitCut
  gcongr

theorem next_card : ∀ᶠ A : ℕ in atTop, (markCut (A+1):ℝ) ≤ (A:ℝ)^250 := by
  filter_upwards [eventually_ge_atTop 1000,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((2:ℝ)^249))] with A b f
  have j : (1000:ℝ) ≤ A := by exact_mod_cast b
  have p := small_cut (A := A+1) (show (1000:ℝ) ≤ ↑(A+1:ℕ) by push_cast; linarith) rfl
  refine p.trans ?_
  calc
    _ ≤ (2*(A:ℝ))^249 := by push_cast; gcongr; linarith
    _ ≤ _ := by
      rw [mul_pow,show 250 = 249+1 from rfl,pow_succ' (A:ℝ) 249]
      exact mul_le_mul_of_nonneg_right f (by positivity)

theorem cut_close (hs : 0 < s) (p : 1000 ≤ a) (t : a^401 ≤ sideR n)
    (e : (M:ℝ) ≤ a^250) (y : 4*jumpExp s ≤ a) :
    |torusTail 3 s M n - latticeTail 3 s M| ≤ a^(-74:ℤ) := by
  have b : 2 ≤ a := le_trans (by norm_num) p
  have j : 0 < jumpExp s := exp_pos _
  have k := Size.small b (by positivity) y
  have m := (Size.of_nat b 250).smaller (Nat.cast_nonneg _) e
  have u := Size.inv (i := -401) b (show a^(-(-401:ℤ)) ≤ sideR n by
    change a^(↑(401:ℕ):ℤ) ≤ _
    rwa [zpow_natCast])
  have q := ((m.div u).mul k).up (j := -74) (by decide)
  exact (lattice_error hs n M 1 (by decide)).trans (by simpa [sideR] using q.le)

theorem upper_leaves_room (p : 1000 ≤ (A:ℝ)) (t : (A:ℝ)^401 ≤ sideR n)
    (e : (M:ℝ) ≤ (A:ℝ)^250) : M ≤ upper n A := by
  have j : 1 ≤ (A:ℝ) := by linarith
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil (V n/(A:ℝ)^82))
  rw [le_div_iff₀ (by have := zero_lt_one.trans_le j; positivity)]
  apply (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (A:ℝ)^82)).trans
  rw [← pow_add]
  exact (pow_le_pow_right₀ j (show 250+82 ≤ (401:ℕ) by decide)).trans
    (t.trans (sideR_le_vol n))


theorem consecutive :
    ∀ᶠ s : ℝ in atTop, ∀ᶠ A : ℕ in atTop,
      latticeTail 3 s (markCut A) - latticeTail 3 s (markCut (A+1)) ≤ 3*(A:ℝ)^(-74:ℤ) := by
  filter_upwards [residual_bound,eventually_gt_atTop 0] with s z hs
  obtain ⟨q,w⟩ := z
  have e := show 0 < (401:ℕ) by decide
  filter_upwards [next_card,(aux_top e).eventually w,aux_logs e q,eventually_ge_atTop 1000,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*jumpExp s))] with A f b l h y
  let n := aux 401 A
  have a : 1000 ≤ (A:ℝ) := by exact_mod_cast h
  have t : (A:ℝ)^401 ≤ sideR n := by
    unfold sideR n
    rw [aux_side e (by omega),Nat.cast_pow]
  have small := (Nat.cast_le.mpr (cut_mono (Nat.le_succ A))).trans f
  have p := abs_le.mp (cut_close hs a t small y)
  have r := abs_le.mp (cut_close hs a t f y)
  have v := (cut_range a t).2.2
  have i := (b A l t).2 1 zero_le_one (by simpa using v)
  have m := tail_anti s n (upper_leaves_room a t f)
  unfold residual at i
  linarith only [p.1,r.2,i,m,exp_pos (-1*(upper n A:ℝ))]



theorem telescope (p : 1000 ≤ a) :
    3*a^(-74:ℤ) ≤ a^(-70:ℤ) - (a+1)^(-70:ℤ) := by
  have h : 1 ≤ a := by linarith
  have b := zero_lt_one.trans_le h
  have u := show 0 < a+1 by positivity
  have t : 3*(a+1) ≤ a^4 :=
    (show 3*(a+1) ≤ a^2 by nlinarith).trans (pow_le_pow_right₀ h (by decide))
  have w : (a+1)^(-69:ℤ) ≤ a^(-69:ℤ) := by
    rw [zpow_neg,zpow_neg]
    change ((a+1)^(69:ℕ))⁻¹ ≤ (a^(69:ℕ))⁻¹
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < a^(69:ℕ))
      (pow_le_pow_left₀ b.le (show a ≤ a+1 by linarith) 69)
  have z : 3*a^(-74:ℤ)*(a+1) ≤ a^(-70:ℤ) := by
    rw [mul_right_comm]
    apply (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ a^(-74:ℤ))).trans_eq
    rw [← zpow_natCast,← zpow_add₀ b.ne']
    rfl
  have i (x : ℝ) (e : 0 < x) : x^(-70:ℤ)*x = x^(-69:ℤ) := by
    rw [← zpow_add_one₀ e.ne']
    rfl
  apply le_of_mul_le_mul_right _ u
  linarith only [w,z,i a b,i (a+1) u]



theorem cut_top : Tendsto markCut atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a+1)] with A h
  have b := le_self_pow₀ (show 1 ≤ A by omega) (show 80 ≠ 0 by decide)
  unfold markCut limitCut
  exact le_trans (by omega : a ≤ 2*(2*A^80)+1)
    (le_self_pow₀ (by omega) (by decide))

theorem limit_mass :
    ∀ᶠ s : ℝ in atTop, ∀ᶠ A : ℕ in atTop,
      latticeTail 3 s (markCut A) - theta 3 s ≤ (A:ℝ)^(-70:ℤ) := by
  filter_upwards [consecutive] with s p
  obtain ⟨N,w⟩ := eventually_atTop.1 p
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1000] with A a h
  have d : Tendsto (fun i => latticeTail 3 s (markCut A) - latticeTail 3 s (markCut i))
      atTop (𝓝 (latticeTail 3 s (markCut A) - theta 3 s)) :=
    tendsto_const_nhds.sub ((cutoff_limit (dim := 3) s).comp cut_top)
  apply le_of_tendsto d
  have e (i : ℕ) (z : A ≤ i) :
      latticeTail 3 s (markCut A) - latticeTail 3 s (markCut i) ≤
      (A:ℝ)^(-70:ℤ) - (i:ℝ)^(-70:ℤ) := by
    induction i, z using Nat.le_induction with
    | base => simp
    | succ i u ih =>
      have y : (1000:ℝ) ≤ ↑i := by exact_mod_cast h.trans u
      have r := (w i (a.trans u)).trans (telescope y)
      rw [Nat.cast_succ]
      linarith only [ih,r]
  exact (eventually_ge_atTop A).mono fun i z =>
    (e i z).trans (sub_le_self _ (by positivity))

theorem theta_mass (s : ℝ) (M : ℕ) : theta 3 s ≤ latticeTail 3 s M :=
  measureReal_mono fun _ h i _ => h i


end CurrentBand
end Gap

end PD3
