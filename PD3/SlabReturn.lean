module

public import PD3.Slab

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Grid
namespace Gap.Wind
open PD3.Dyadic MarkedCurrent Pin Pulse
variable {s : ℝ} {n t i M : ℕ} {ω : Ω} {x : Point 3 n}
theorem slab_probability (hs : 0 < s) (x : Point 3 n) (M : ℕ) :
    sideR n ^ 2 * (spatialLaw s n).prob (fun σ => roam x (slab x) M σ) ≤
      64 * ∫ ω, rootMax s n M x.val ω ∂law 3 s := by
  let f := fun σ : State n => ind (roam x (slab x) M σ)
  rw [Law.prob,spatial_E,← integral_const_mul,← integral_const_mul]
  refine integral_mono ((state_integrable s n f).const_mul _) ((root_int hs M x.property).const_mul _)
    (fun ω => ?_)
  by_cases a : roam x (slab x) M (physical s n ω)
  · rw [ind_true a,mul_one]
    exact roam_max a
  rw [ind_false a,mul_zero]
  exact mul_nonneg (by norm_num) (root_nn ..)

def jointExit {n : ℕ} (x : Point 3 n) (M : ℕ) (σ : State n) :=
  ind (roam x (slab x) M σ ∧ (orbitIn univ σ x).card ≤ M)

theorem slab_return :
    ∀ᶠ s : ℝ in atTop, ∃ k : ℕ, ∀ᶠ n in atTop, ∀ (x : Point 3 n) (M : ℕ), 0 < M →
      V n * (spatialLaw s n).E (jointExit x M) ≤ M * logSide n ^ k := by
  filter_upwards [roam_scale,root_slow,eventually_gt_atTop 0] with s g l hs
  obtain ⟨k,v⟩ := l
  obtain ⟨a,b⟩ := g _ ((slow_const 64).mul (slow_log.pow k))
  refine ⟨a,?_⟩
  filter_upwards [v,b] with n h e
  intro x M m
  refine e x _ M m (slab_contains x) ((slab_probability hs x M).trans ?_)
  rw [mul_left_comm (M:ℝ)]
  exact mul_le_mul_of_nonneg_left (h M x.val x.property) (by norm_num)

theorem joint_exit_true (z : peak s n 0 ω ≤ rangeStep n)
    (h : life s n x.val ω ≤ M)
    (c : D s n ω (orbitIn (sites 3 n) (box s n ω) x.val) 0 ≠ 0) :
    jointExit x M (physical s n ω) = 1 := by
  apply ind_true
  have u : 0 < life s n x.val ω := card_pos.mpr ⟨_,self_mem _ x.property⟩
  exact ⟨winding_roams z h c,((between_actual s ω x 0 M).mpr ⟨u,h⟩).2⟩

end Gap.Wind

end PD3
