module

public import PD3.LogBill
public import PD3.WindingScatter
public import PD3.PinPhysical

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
open Toth34.Grid Canopy Probe Probe.Layout
variable {B m n : ℕ} {s δ : ℝ}

open MeshLift
variable {u : ℝ}

def normalRate (B : ℕ) (P : Profile B) (s δ : ℝ) (n : ℕ) :=
  flatFee (V n) B P (testLevel n) (side n) (spanLength B P.n s n)
    (fineLevel n) (lastLevel n) s δ (thinning n) / V n

theorem normal_small (P : Profile B) (h : 0 < s) (p : 0 < δ) :
    Polylog (normalRate B P s δ) := by
  have y := ((aux_small B P.n P.a h).add (slow_const 1)).mul (clock_small B P.n h p)
  simpa only [normalRate,flatFee,auxCount,clockRate,mul_div_assoc,Polylog,Below] using y

theorem uniform_scatter (b : 100000 ≤ B) (P : Profile B)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ) (hs : 8*P.s.u ≤ s) (z : 1 ≤ s) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ A : Finset (Point 3 n),
      ∀ a : Fin 3, (∫ ω, actualScatter s a A ω ∂law 3 s) / V n ≤ logSide n ^ k := by
  have h : 0 < s := zero_lt_one.trans_le z
  have r : 16 ≤ B^P.n := by
    have e : (16:ℝ) ≤ (↑(B^P.n:ℕ):ℝ) := by linarith only [z,cost.2.2.2.1]
    exact_mod_cast e
  obtain ⟨k,c⟩ := normal_small P h cost.2.1
  refine ⟨k,?_⟩
  filter_upwards [c,eventually_ge_atTop 3,level_ok b P.a,tune_large b P.a h r] with n e n₀ g t
  intro A a
  have y := actual_bound n₀ g.1 P g.2 dt cost hs t A a
  exact (div_le_div_of_nonneg_right y (V_pos n).le).trans
    ((le_abs_self (normalRate B P s δ n)).trans e.2)

end Gap.Wind

open Gap Gap.Wind MeshLift

/-- A joint bound for all sufficiently large physical sides, all three directions and all
deterministic pin sets, including the empty and full sets.
The power depends on the fixed time, not on the choice of pins. -/
theorem scatter_polylog :
    ∀ᶠ s : ℝ in atTop, ∃ k : ℕ, ∀ᶠ n in atTop,
      ∀ A : Finset (Point 3 n), ∀ a : Fin 3,
      (∫ ω, actualScatter s a A ω ∂law 3 s) / V n ≤ Real.log (side n:ℝ) ^ k := by
  let B := max (max 100000 (81^4*320^2)) (8^111)
  have b : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have a : Grid.Ample B := (le_max_right ..).trans (le_max_left ..)
  filter_upwards [adapt b a (le_max_right ..),eventually_ge_atTop 1] with s o z
  obtain ⟨P,_,_,h,t,c⟩ := o
  exact uniform_scatter b P t c h z

theorem winding_polylog :
    ∀ᶠ s : ℝ in atTop, ∃ k : ℕ, ∀ᶠ n in atTop,
      (∫ ω, Phi s n ω ∂law 3 s) ≤ Real.log (side n:ℝ) ^ k := by
  filter_upwards [scatter_polylog] with s h
  obtain ⟨k,e⟩ := h
  refine ⟨k,?_⟩
  filter_upwards [e] with n hn
  have v := hn ∅ 0
  simp_rw [scatter_Phi] at v
  rwa [integral_mul_const,mul_div_cancel_right₀ _ (V_pos n).ne'] at v


end PD3
