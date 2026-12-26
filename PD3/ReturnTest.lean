module

public import PD3.InitialSizes

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
variable {f g h : ℕ → ℝ}
open Toth34.Grid Canopy MarkedCurrent
variable {B W n r k : ℕ} {s t d : ℝ}

def ReturnTest (s : ℝ) (n a M : ℕ) (c e : ℝ) :=
  ∀ (x : Point 3 n) (m : ℕ) (H : State n → ℝ),
    LocalTest x m H → (∀ σ, H σ ∈ Set.Icc (0:ℝ) 1) →
      (spatialLaw s n).E (clipped x (a+m) M H) ≤
        4 * (c * (spatialLaw s n).E H + e)

/-- Uniform in the starting site, in the number of observed legs,
and in all the bounded weights measurable on this prefix. -/
theorem return_powers :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, 0 < k → ∃ (a : ℕ → ℕ) (c e : ℕ → ℝ),
      subSide (fun n => 2*a n + 1) ∧ PowerDecay c ∧ Rapid e ∧
      ∀ᶠ n in atTop, 0 ≤ c n ∧ 0 ≤ e n ∧
        ∀ M : ℕ, M^k * side n ≤ volumeN n ^ k → ReturnTest s n (a n) M (c n) (e n) := by
  let B := max (max 100000 (81^4*320^2)) (8^111)
  have b : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have a : Ample B := (le_max_right ..).trans (le_max_left ..)
  have z : 8^111 ≤ B := le_max_right ..
  filter_upwards [Gap.adapt b a z] with s h
  obtain ⟨P,t,d,hs,dt,cost⟩ := h
  intro k p
  let W := 20*k
  have w : 20 ≤ W := by unfold W; omega
  have w₀ : 0 < W := by omega
  refine ⟨localCut B W,_,_,gap_room b w P.a,rate_decay b w₀ P.a P.n s d,
    fail_rapid b w₀ P.a (B^P.n) (t^103),?_⟩
  filter_upwards [level_ok b P.a,eventually_ge_atTop (B^P.n),
    fit_reach b (by omega : 10 ≤ W) P.a P.n,gap_fits b p (le_refl W) P.a P.n]
      with n g rad e f
  have tp : 0 < t := by linarith [cost.1]
  refine ⟨sqrt_nonneg _,by unfold depthCost; positivity,?_⟩
  intro M h x m H hH hu
  have i := f M h
  exact physical_initial g.1 P g.2 dt cost hs (rad.trans (Nat.le_add_right n 3))
    (Nat.div_le_self _ W) e.1 e.2.1 i.1 i.2 hH hu

theorem return_test (k : ℕ) (p : 0 < k) :
    ∀ᶠ s : ℝ in atTop, ∃ (a : ℕ → ℕ) (c e : ℕ → ℝ),
      subSide (fun n => 2*a n + 1) ∧ PowerDecay c ∧ Rapid e ∧
      ∀ᶠ n in atTop, 0 ≤ c n ∧ 0 ≤ e n ∧
        ∀ M : ℕ, M^k * side n ≤ volumeN n ^ k → ReturnTest s n (a n) M (c n) (e n) :=
  return_powers.mono fun _ h => h k p

end Gap.Wind

end PD3
