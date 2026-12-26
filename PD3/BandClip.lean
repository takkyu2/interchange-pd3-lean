module

public import PD3.BandHit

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

variable {U : ℕ}

theorem discrepancy_numeric (A : Finset (Point 3 n)) (hs : 0 < s) (k : 1000 ≤ a)
    (cost : cubicCost s ≤ a) (h : ρ ∈ Set.Icc 0 1)
    (fixed : (A.card:ℝ)/V n ≤ a^(-400:ℤ)) (p : ρ ≤ a^(-400:ℤ))
    (m : (M:ℝ) ≤ a^250) (c : M ≤ U)
    (r : residual s ρ n M U ≤ a^(-69:ℤ)) :
    discrepancy d A s ρ M ≤ V n * a^(-18:ℤ) := by
  have b : 2 ≤ a := le_trans (by norm_num) k
  have e : 0 < a := lt_of_lt_of_le (by norm_num) b
  have v := V_pos n
  have y := Size.of_bounds b (by positivity : 0 ≤ (A.card:ℝ)/V n) fixed
  have z := Size.of_bounds b h.1 p
  have q := (Size.of_nat b 250).smaller (Nat.cast_nonneg _) m
  have x := Size.of_bounds b (show 0 ≤ residual s ρ n M U from
    add_nonneg (sub_nonneg.mpr (tail_anti s n c)) (Real.exp_pos _).le) r
  have t := Size.small b (by unfold cubicCost clockMom stepMom jumpExp; positivity) cost
  have j := Size.inv (i := -20) b (show a^(-(-20:ℤ)) ≤ a^20 by
    change a^(↑(20:ℕ):ℤ) ≤ _
    rw [zpow_natCast])
  have l := ((((Size.of_nat b 20).pow 2).mul (x.add ((y.add z).mul q))).add
    (t.div j)).up (j := -18) (by decide)
  refine (discrepancy_bound d A hs h c (pow_pos e 20)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l.le v.le)
  apply le_of_eq
  rw [mul_add (V n) _ (cubicCost s / a^20),mul_left_comm (V n) ((a^20)^2),
    mul_add (V n) (residual s ρ n M U),← mul_assoc (V n) (_ + ρ),
    mul_add (V n) _ ρ,mul_div_cancel₀ _ v.ne',mul_div_assoc (V n)]

theorem clipping :
    ∀ᶠ s : ℝ in atTop, ∃ q : ℕ, ∀ᶠ A : ℕ in atTop, ∀ n : ℕ, (A:ℝ)^401 ≤ sideR n →
      ∀ ρ : ℝ, ρ ∈ Set.Icc 0 1 → logSide n ^ q ≤ ρ*V n → (A:ℝ)^400 ≤ ρ*V n →
      ρ ≤ (A:ℝ)^(-400:ℤ) →
      ∀ W : Finset (Point 3 n), (W.card:ℝ)/V n ≤ (A:ℝ)^(-400:ℤ) →
      ∀ d : Fin 3, discrepancy d W s ρ (markCut A) ≤ V n * (A:ℝ)^(-18:ℤ) := by
  filter_upwards [small_residual,eventually_gt_atTop 0] with s u hs
  obtain ⟨q,w⟩ := u
  refine ⟨q,?_⟩
  filter_upwards [w,eventually_ge_atTop 1000,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (cubicCost s))] with A e b f
  intro n h ρ p l i a W v d
  obtain ⟨U,c,r⟩ := e n h ρ p.1 l i
  have k : 1000 ≤ (A:ℝ) := by exact_mod_cast b
  exact discrepancy_numeric d W hs k f p v a (cut_250 k) c r

end CurrentBand
end Gap

end PD3
