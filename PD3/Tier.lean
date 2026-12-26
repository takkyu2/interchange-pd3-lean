module

public import PD3.FastFailures
public import PD3.TailPower

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real Toth34.Grid
namespace Gap.Wind
open Canopy
variable {f g : ℕ → ℝ} {B W k n r : ℕ} {s d : ℝ}

def tier (k n : ℕ) := testLevel n * (k+1)

theorem tier_pow (B k : ℕ) : Polylog (fun n => ((B ^ tier k n:ℕ):ℝ)) := by
  simp only [tier,pow_mul,Nat.cast_pow]
  simpa only [Nat.cast_pow] using (base_pow_small B).pow (k+1)

theorem tier_load (k : ℕ) (a : Levels) : Polylog (fun n => capacity a (tier k n)) := by
  have t := tier_pow 2 k
  simp only [Nat.cast_pow,Nat.cast_ofNat] at t
  exact (slow_const _).mul t

theorem tier_reach (B R k : ℕ) : Polylog (fun n => (reach B R (tier k n):ℝ)) := by
  have p : Polylog (fun n => (width B R (tier k n):ℝ)) := by
    simp only [width,Nat.cast_mul]
    exact (slow_const _).mul (tier_pow B k)
  simp only [reach,Nat.cast_mul]
  exact ((slow_const _).mul p).mul (tier_pow 2 k)

theorem tier_size (B r k : ℕ) : Polylog (fun n => (boxSize B r (tier k n):ℝ)) := by
  simp only [boxSize,Nat.cast_pow,Nat.cast_add,Nat.cast_mul]
  exact (((slow_const _).mul (tier_reach B _ k)).add (slow_const _)).pow 3

theorem tier_fits (b : 100000 ≤ B) (a : Levels) (r k : ℕ) :
    ∀ᶠ n in atTop, tier k n ≤ level B n ∧ 4*reach B (B^r) (tier k n) < side n := by
  filter_upwards [level_ok b a,((slow_const ((1000*B:ℕ):ℝ)).mul (tier_pow B k)).lt_side,
    ((slow_const ((4:ℕ):ℝ)).mul (tier_reach B (B^r) k)).lt_side] with n g hn p
  constructor
  · have e : 1000*B*B^tier k n < side n := by
      unfold sideR at hn
      exact_mod_cast (lt_of_le_of_lt (le_abs_self _) hn)
    by_contra! bad
    exact (not_le_of_gt g.1.high)
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right g.1.pos bad.le)).trans e.le)
  unfold sideR at p
  exact_mod_cast (lt_of_le_of_lt (le_abs_self _) p)

end Gap.Wind

end PD3
