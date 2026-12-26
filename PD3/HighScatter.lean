module

public import PD3.PowerActual

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
open Toth34.Grid Canopy Probe Probe.Layout
variable {B m n : ℕ} {s δ : ℝ}
open Current.Moment

theorem mod_damage (B m e : ℕ) (h : 0 < s) :
    Moderate (fun n => Spectrum.damage (volumeN n) (pinRange B m e s n) (lastLevel n) e
      (V n) (32*s/thinning n) (modeWeight B m e s n) (currentPrice B m e s n)) :=
  ((((slow_normal B m e h).moderate.mul mod_volume).add
    ((mod_penalty B m e h).mul (mod_const 2))).pow _)

theorem hazard_small (B m e : ℕ) (h : 0 < s) (u : ℝ) :
    Polylog (fun n =>
      Spectrum.damage (volumeN n) (pinRange B m e s n) (lastLevel n) e
        (V n) (32*s/thinning n) (modeWeight B m e s n) (currentPrice B m e s n) *
      Spectrum.highRisk (V n) B (B^m) (side n) (testLevel n) e u
        (32*s/thinning n) (thinning n)) := by
  have z := mod_damage B m e h
  have c := (mod_const 1).add
    (((active_small s).moderate.mul mod_volume).div inv_thin.moderate)
  have a := ((rapid_at_test_level B (B^m) 1).prod c).prod z
  have b := (rapid_at_test_level B (B^m) ((u^104)^(2*e))).prod z
  simpa only [Spectrum.highRisk,mul_add] using a.small.add b.small

theorem discard_small (e : ℕ) (h : 0 < s) (p : 0 < δ) :
    Polylog (fun n => Spectrum.discard e (V n) s δ (thinning n)) := by
  have y := ((mod_const 2).mul (((active_small s).moderate.mul mod_volume).add mod_volume)).pow
    (2*(e+1))
  have a := (((rapid_marks p).prod ((mod_const 8).mul mod_volume)).right y).small
  have b := (((rapid_marks (by positivity : 0 < 32*s)).prod mod_volume).right y).small
  have z := (slow_const (12^(e+1))).mul ((a.add b).add
    ((slow_const (Leg.factor (2*(e+1)))).mul rapid_volume.small))
  simpa only [Spectrum.discard,add_mul] using z

theorem leg_small (B m e : ℕ) (h : 0 < s) :
    Polylog (fun n => Spectrum.legRate s (modeWeight B m e s n) (lastLevel n) e) :=
  (((slow_const 1).add ((modeWeight_small B m e h).mul (last_small.add (slow_const 1)))).pow
    (e+1)).mul (slow_const _)

theorem adjust_large (b : 100000 ≤ B) (a : Levels) (h : 0 < s) (r : 16 ≤ B^m) (e : ℕ) :
    ∀ᶠ n in atTop, Spectrum.adjust (volumeN n) B m (testLevel n) (side n) (level B n)
      (pinRange B m e s n) (fineLevel n) (lastLevel n) e s (thinning n)
        (modeWeight B m e s n) := by
  filter_upwards [last_end,offset_fits b a m,((modeWeight_small B m e h).pow 2).lt_side,
    ((slow_const 4).mul (needed_small B m e h)).lt_side] with n z t g l
  obtain ⟨u,v⟩ := range_dominates B m e s n
  have d : 4*lengthNeeded e (pinRange B m e s n) < side n := by
    unfold sideR at l
    exact_mod_cast lt_of_le_of_lt (le_abs_self _) l
  exact ⟨t,r,u,d,thinning_pos n,thinning_half n,top_fine _,z,
    ⟨modeWeight_one B m e s n,v,(le_abs_self _).trans g.le⟩,le_rfl⟩

end Gap.Wind

open Real
namespace Gap.Wind
open Toth34.Grid Canopy Probe Probe.Layout
variable {B m n : ℕ} {s δ : ℝ}
open Current.Moment

theorem bill_scale {V : ℝ} (v : 0 < V) (e : ℕ) (C A Q H T : ℝ) :
    (2*master e*(C*V)+((A*V)^(e+1)+Q*H)+T)/V^(e+1) =
    2*master e*C*(V⁻¹)^e + (A^(e+1)+Q*H*(V⁻¹)^(e+1)) + T*(V⁻¹)^(e+1) := by
  rw [add_div,add_div,add_div,mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ v.ne')]
  rw [inv_pow,inv_pow,pow_succ]
  field_simp

def reduced (B m e : ℕ) (s δ u : ℝ) (n : ℕ) :=
  Spectrum.totalBill (volumeN n) (V n) B m (testLevel n) (side n) (pinRange B m e s n)
    (fineLevel n) (lastLevel n) e s δ (thinning n) (modeWeight B m e s n) u / V n ^ (e+1)

theorem reduced_small (B m e : ℕ) (h : 0 < s) (p : 0 < δ) (u : ℝ) :
    Polylog (reduced B m e s δ u) := by
  have a := ((slow_const (2*master e)).mul (leg_small B m e h)).mul (inv_volume.pow e)
  have b := ((slow_normal B m e h).pow (e+1)).add
    ((hazard_small B m e h u).mul (inv_volume.pow (e+1)))
  have c := (discard_small e h p).mul (inv_volume.pow (e+1))
  unfold reduced Spectrum.totalBill Spectrum.highBill Spectrum.primary
  simp only [bill_scale (V_pos _)]
  exact (a.add b).add c

def due (B : ℕ) (P : Profile B) (e : ℕ) (s δ u : ℝ) (n : ℕ) :=
  Spectrum.flatPrice (volumeN n) (V n) B P (testLevel n) (side n)
    (pinRange B P.n e s n) (fineLevel n) (lastLevel n) e s δ (thinning n)
    (modeWeight B P.n e s n) u / V n ^ (e+1)

theorem due_small (P : Profile B) (e : ℕ) (h : 0 < s) (p : 0 < δ) (u : ℝ) :
    Polylog (due B P e s δ u) := by
  have a := (extras_small B P.n e P.a h).pow (e+1)
  have b := (slow_const 2).mul ((inv_volume.pow (e+1)).add (reduced_small B P.n e h p u))
  unfold due
  simpa only [Polylog,Below,Spectrum.flatPrice,extras,reduced,mul_div_assoc,add_div,one_div,inv_pow]
    using a.mul b

end Gap.Wind

open Real
namespace Gap.Wind
open Toth34.Grid Canopy Probe Probe.Layout
variable {B m n : ℕ} {s δ : ℝ}
open Current.Moment
open MeshLift
variable {u : ℝ}

theorem uniform_high (e : ℕ) (b : 100000 ≤ B) (P : Profile B)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ) (hs : 8*P.s.u ≤ s) (z : 1 ≤ s) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ A : Finset (Point 3 n),
      ∀ a : Fin 3, (∫ ω, actualScatter s a A ω ^ (e+1) ∂law 3 s) / V n ^ (e+1) ≤ logSide n ^ k := by
  have h : 0 < s := zero_lt_one.trans_le z
  have r : 16 ≤ B^P.n := by
    have e : (16:ℝ) ≤ (↑(B^P.n:ℕ):ℝ) := by linarith only [z,cost.2.2.2.1]
    exact_mod_cast e
  obtain ⟨k,c⟩ := due_small P e h cost.2.1 u
  refine ⟨k,?_⟩
  filter_upwards [c,eventually_ge_atTop 3,level_ok b P.a,adjust_large b P.a h r e] with n ze n₀ g t
  intro A a
  have y := actual_high n₀ g.1 P g.2 dt cost hs t A a
  exact (div_le_div_of_nonneg_right y (pow_nonneg (V_pos n).le (e+1))).trans
    ((le_abs_self (due B P e s δ u n)).trans ze.2)

end Gap.Wind

open Gap Gap.Wind MeshLift

/-- A joint bound for all sufficiently large physical sides, all three directions and all
deterministic pin sets, including the empty and full sets.
The bound is uniform over the pins. Its exponent can depend on the time and the moment. -/
theorem scatter_moments :
    ∀ᶠ s : ℝ in atTop, ∀ e : ℕ, ∃ k : ℕ, ∀ᶠ n in atTop,
      ∀ A : Finset (Point 3 n), ∀ a : Fin 3,
      (∫ ω, actualScatter s a A ω ^ (e+1) ∂law 3 s) / V n ^ (e+1) ≤ Real.log (side n:ℝ) ^ k := by
  let B := max (max 100000 (81^4*320^2)) (8^111)
  have b : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have a : Grid.Ample B := (le_max_right ..).trans (le_max_left ..)
  filter_upwards [adapt b a (le_max_right ..),eventually_ge_atTop 1] with s o z
  obtain ⟨P,_,_,h,t,c⟩ := o
  intro e
  exact uniform_high e b P t c h z

/-- The same threshold works for every fixed integer moment. -/
theorem winding_moments :
    ∀ᶠ s : ℝ in atTop, ∀ e : ℕ, ∃ k : ℕ, ∀ᶠ n in atTop,
      (∫ ω, Phi s n ω ^ (e+1) ∂law 3 s) ≤ Real.log (side n:ℝ) ^ k := by
  filter_upwards [scatter_moments] with s h
  intro e
  obtain ⟨k,z⟩ := h e
  refine ⟨k,?_⟩
  filter_upwards [z] with n hn
  have v := hn ∅ 0
  simp_rw [scatter_Phi,mul_pow] at v
  rwa [integral_mul_const,mul_div_cancel_right₀ _ (pow_ne_zero _ (V_pos n).ne')] at v

end PD3
