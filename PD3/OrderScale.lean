module

public import PD3.SwitchPrice

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Gap Gap.Wind Pin TraceArc MarkedCurrent PD3.Dyadic Real
set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {s ε L H : ℝ} {n r : ℕ} {ω : Ω} {σ : State n}

open Toth34.Grid Toth34.Slots Gap.Canopy Pulse

theorem lower_cut {B : ℕ} (b : 100000 ≤ B) (y : Levels) :
    ∀ᶠ n in atTop, side n ^ 2 ≤ Pulse.window B n := by
  filter_upwards [level_ok b y,(base_top (B := B) (by omega)).eventually (eventually_ge_atTop 2)]
    with n u e
  have w := (base_powers u.1).2.2.2
  have q : base B n ^ 11 ≤ sideR n := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (sideR_pos n).le
    rw [← pow_mul,← vol_cube]
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ base B n)
      (by decide : 11*3 ≤ 1000)).trans w
  have r : sideR n ^ 2 ≤ (Pulse.window B n:ℝ) := by
    refine le_trans ?_ (window_pre e w).2.1
    rw [le_div_iff₀ (by positivity),vol_cube,pow_succ _ 2]
    exact mul_le_mul_of_nonneg_left q (sq_nonneg _)
  unfold sideR at r
  exact_mod_cast r

theorem exchange_price {B : ℕ} (b : 100000 ≤ B) (y : Levels) :
    PowerDecay (fun n => 205 / base B n) := by
  have p : 0 < period B := by linarith [big_period b]
  have u : PowerDecay (fun n => (base B n)⁻¹) := by
    refine PowerDecay.inv _ p ?_
    filter_upwards [level_ok b y,
      (depth_top (B := B) (by omega) (by decide : 0 < 100)).eventually (eventually_ge_atTop 1)]
      with n u v
    exact (sideR_le_vol n).trans (base_upper u.1 v)
  simpa only [div_eq_mul_inv] using u.prod (slow_const 205)

def hitRate (n r : ℕ) := ((↑(2*r:ℕ):ℝ) + 1) / V n

theorem setup_order :
    ∀ᶠ s : ℝ in atTop, ∃ (R : ℕ → ℕ) (E : ℕ → ℝ) (k : ℕ), 0 < k ∧
      PowerDecay E ∧ PowerDecay (fun n => hitRate n (R n)) ∧
      PowerDecay (fun n => band s n (R n)) ∧ PowerDecay (fun n => priceData s n (R n)) ∧
      ∀ᶠ n in atTop, side n ^ 2 ≤ R n ∧ (2*R n)^k * side n ≤ volumeN n^k ∧
        Pulse.Exchange (spatialLaw s n) (R n) (E n) := by
  let B := max (max 100000 (81^4*320^2)) (8^111)
  have b : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have a : Ample B := (le_max_right ..).trans (le_max_left ..)
  have z : 8^111 ≤ B := le_max_right ..
  obtain ⟨_,P,_⟩ := (Gap.adapt b a z).exists
  have c := lower_cut b P.a
  have u := (window_scale b P.a).2.2
  have p : 0 < period B := by linarith [big_period b]
  filter_upwards [Pulse.exchange b a z,price_decay,band_decay] with s h v f
  refine ⟨Pulse.window B,_,period B,p,exchange_price b P.a,?_,
    f _ p _ ?_ (u 2),v _ p _ (by simpa only [one_mul] using u 1),
    c.and ((u 2).and h)⟩
  · simpa only [hitRate,add_div] using (ratio_small p (u 2)).add volume_small
  filter_upwards [c] with n t
  rw [_root_.sq] at t
  exact (Nat.mul_le_mul_right _ (by unfold side; omega : 2 ≤ side n)).trans t

def bill (s : ℝ) (n r m : ℕ) (L H ε : ℝ) :=
  shuffleCost m L ((m:ℝ)^2 * hitRate n r + m * band s n r) ε (H * priceData s n r)

theorem bill_small {R : ℕ → ℕ} {E : ℕ → ℝ} (a : PowerDecay E)
    (b : PowerDecay (fun n => hitRate n (R n))) (c : PowerDecay (fun n => band s n (R n)))
    (d : PowerDecay (fun n => priceData s n (R n))) {m : ℕ → ℕ} {l q : ℕ → ℝ}
    (p : Polylog (fun n => (m n:ℝ))) (u : Polylog l) (v : Polylog q) :
    PowerDecay (fun n => bill s n (R n) (m n) (l n) (q n) (E n)) := by
  have y := (b.prod (p.pow 2)).add (c.prod p)
  exact ((((y.add a).prod ((slow_const 6).mul u)).add
      ((d.prod v).prod (slow_const 2))).prod (p.pow 3)).add (y.prod ((slow_const 2).mul u))

def delta (σ : State n) (r : ℕ) (g : Point 3 n → Point 3 n → ℝ) (f : Payoff I) :=
  (batch I (Point 3 n)).E (fun x =>
    (shuffle (roster σ x r)).E (assess x r f (mass n) g σ) -
    assess x r f (mass n) g σ (order σ x))

theorem order_delta (h : Pulse.Exchange (spatialLaw s n) r ε) (hL : 0 ≤ L)
    (hH : 0 ≤ H) {f : Payoff I} (a : BoundedTest f L) (b : Regular f H) :
    |(spatialLaw s n).E (fun σ => delta σ r (value n) f)| ≤
      bill s n r (Fintype.card I) L H ε := by
  have z := V_pos n
  have w := assess_changes (r := r) b (one_div_pos.mpr z).le (move_pos n).le
    (mass_le (n := n)) value_le (fun _ => div_nonneg (Nat.cast_nonneg r) z.le) (cap_nn r)
    (fun σ => mass_range σ r) (fun σ => cap_range σ r)
  have t := sample_order h hL (G := fun x => assess x r f (mass n) (value n))
    (fun x σ ρ => a ..) (fun σ => mul_nonneg hH (add_nonneg (by positivity)
      (add_nonneg (mul_nonneg (by norm_num) (cap_nn ..)) (move_pos _).le))) w
  simp only [sample,Law.pair_E,Law.const_mul,Law.add,Law.const,lossRate,shortage,vol_eq] at t
  simp only [delta,Law.sub]
  exact t

end Marks

end PD3
