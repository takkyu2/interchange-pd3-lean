module

public import PD3.BandLedger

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

open Wind
variable {k i l r J : ℕ} {ρ x y : ℝ}

open Real
variable {ε : ℝ}

def steps (q n : ℕ) := testLevel n * q
def linePins (q n : ℕ) := diagonal (world n) ((2^steps q n)^2)

theorem step_capacity (q n : ℕ) : (2:ℝ)^steps q n = tests n ^ q :=
  pow_mul _ _ _

theorem step_lower (q : ℕ) (u : 1 ≤ logSide n) :
    logSide n^q ≤ (2:ℝ)^steps q n := by
  rw [step_capacity]
  exact pow_le_pow_left₀ (zero_le_one.trans u)
    ((le_self_pow₀ u (by decide : 2 ≠ 0)).trans (tests_lower n)) _

theorem line_slow (q : ℕ) : Polylog (fun n => ((linePins q n).card:ℝ)) := by
  refine (((slow_const 2).mul ((tests_small.pow q).pow 2)).add (slow_const 1)).mono ?_
  refine Eventually.of_forall fun n => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _),← step_capacity]
  unfold linePins
  exact_mod_cast diagonal_size (world n) ((2^steps q n)^2)

theorem line_ready (q : ℕ) :
    ∃ m : ℕ, ∀ᶠ n in atTop, ∀ ρ : ℝ, logSide n^m ≤ ρ*V n →
      logSide n^q ≤ (2:ℝ)^steps q n ∧
      ((2:ℝ)^steps q n)^800 ≤ ρ*V n ∧
      (linePins q n).card ≤ side n ∧
      4*((linePins q n).card:ℝ)^2*(1+tests n) ≤ ρ*V n ∧
      ((linePins q n).card:ℝ)^2 ≤ V n := by
  obtain ⟨i,a⟩ := ((slow_const 4).mul ((line_slow q).pow 2)).mul ((slow_const 1).add tests_small)
  obtain ⟨j,b⟩ := (tests_small.pow q).pow 800
  refine ⟨max i j,?_⟩
  filter_upwards [a,b,(line_slow q).lt_side] with n h k t
  intro ρ r
  have l : 1 ≤ logSide n := by linarith only [h.1]
  have v : ((linePins q n).card:ℝ) ≤ sideR n := (le_abs_self _).trans t.le
  refine ⟨step_lower q l,?_,Nat.cast_le (α := ℝ) |>.mp v,?_,?_⟩
  · rw [step_capacity]
    exact (le_abs_self _).trans (k.2.trans ((pow_le_pow_right₀ l (le_max_right ..)).trans r))
  · exact (le_abs_self _).trans (h.2.trans ((pow_le_pow_right₀ l (le_max_left ..)).trans r))
  rw [vol_cube]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) v _).trans
    (pow_le_pow_right₀ (by linarith [sideR_ge n]) (by decide))

theorem flat_error (s : ℝ) (k : ℕ) : ∀ᶠ n in atTop,
    (lastLevel n+1:ℝ)^(k+1) *
      (16*(V n)^2*(sideR n)^2*clockMom s 2 * exp (-tests n)) ≤ 1 := by
  have t := (last_small.add (slow_const 1)).pow (k+1)
  have u := (((mod_const 16).mul (mod_volume.pow 2)).mul
    (mod_side.pow 2)).mul (mod_const (clockMom s 2))
  have f := (rapid_threshold.prod u).prod t.moderate
  filter_upwards [f 0] with n h
  rw [pow_zero,mul_one] at h
  exact (le_abs_self _).trans h


theorem cap_sum {y : ℝ} (vy : 0 ≤ y) (J m k : ℕ) :
    ∑ _i ∈ Ico J (m+1), (m+1:ℝ)^k * y ≤ (m+1:ℝ)^(k+1)*y := by
  rw [sum_const,nsmul_eq_mul,pow_succ',← mul_assoc]
  have h : ((Ico J (m+1)).card:ℝ) ≤ (m+1:ℝ) := by
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le (m+1) J
  gcongr

theorem removed_tail (hs : 0 < s) (h : ρ ∈ Set.Icc 0 1) (W : Finset (Point 3 n))
    (a : 4*(W.card:ℝ)^2*(1+tests n) ≤ ρ*V n) (u : (W.card:ℝ)^2 ≤ V n)
    (v : Tent.RangeEnd (side n) (lastLevel n))
    (b : (lastLevel n+1:ℝ)^(k+1) *
      (16*(V n)^2*(sideR n)^2*clockMom s 2 * exp (-tests n)) ≤ 1) (J : ℕ) :
    (∑ i ∈ Ico J (lastLevel n+1),
        (i+1:ℝ)^k * average d (∅ : Finset (Point 3 n)) s ρ (2^i)) ≤
      4 * (∑ i ∈ Ico J (lastLevel n+1), (i+1:ℝ)^k * average d W s ρ (2^i)) + 1 := by
  let y := 16*(V n)^2*(sideR n)^2*clockMom s 2 * exp (-tests n)
  have e : 0 ≤ clockMom s 2 := by unfold clockMom; positivity
  have vy : 0 ≤ y := by unfold y; positivity
  apply le_trans _ (add_le_add le_rfl ((cap_sum vy J (lastLevel n) k).trans b))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have i₀ := Nat.le_of_lt_succ (mem_Ico.mp hi).2
  have l := le_trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) i₀)) v.1
  have r : ((2^i:ℕ):ℝ) ≤ sideR n := Nat.cast_le.mpr (by omega)
  have z := unpin d hs h (tests_pos n).le a u (by positivity : 0 < (2:ℕ)^i) l
  refine (mul_le_mul_of_nonneg_left z (by positivity)).trans ?_
  rw [mul_add,mul_left_comm _ (4:ℝ)]
  apply add_le_add le_rfl
  unfold y
  gcongr



/-- No deterministic pins. Uniformity in the Bernoulli density includes both
the sparse and the lattice comparison regimes. -/
theorem pure_tails :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, ∃ q : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop,
      ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop, ∀ ρ : ℝ,
      logSide n^q ≤ ρ*V n → ρ ∈ Set.Icc 0 1 → ρ^r*sideR n ≤ 1 →
      ∀ d : Fin 3, (∑ i ∈ Ico J (lastLevel n+1),
        (i+1:ℝ)^k * average d (∅ : Finset (Point 3 n)) s ρ (2^i)) ≤ ε*V n := by

  filter_upwards [weighted_tails,eventually_gt_atTop 0] with s g hs
  intro k
  obtain ⟨q,a⟩ := g k
  obtain ⟨m,v⟩ := line_ready q
  refine ⟨m,?_⟩
  intro ε p
  filter_upwards [a (ε/8) (by positivity)] with J f
  intro r j
  filter_upwards [f r j,v,flat_error s k,last_end,sideR_top.eventually
    (eventually_ge_atTop (2/ε))] with n h e b l i
  intro ρ y t z d
  obtain ⟨w,w',w₀,w₁,w₂⟩ := e ρ y
  have k₀ := h (steps q n) ρ w w' t z (linePins q n) (Subset.refl _) w₀ d
  have c₀ : sideR n ≤ V n := by
    rw [vol_cube]
    exact le_self_pow₀ (by linarith [sideR_ge n]) (by decide)
  have c := (div_le_iff₀ p).mp (i.trans c₀)
  apply (removed_tail d hs t _ w₁ w₂ l b J).trans
  linarith only [k₀,c]


end CurrentBand
end Gap

end PD3
