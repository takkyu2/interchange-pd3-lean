module

public import PD3.PortCross

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Current MeshLift Wind Marks
set_option synthInstance.maxSize 512
variable {s ρ t L₀ D₀ : ℝ} {n e : ℕ} {P : Finset (Point 3 n)} {ω : Ω}

theorem void_payment :
    ∀ᶠ s : ℝ in atTop, ∀ u : ℕ → ℝ, Polylog u →
      ∃ q : ℕ, ∀ᶠ n in atTop, ∀ ρ ∈ Set.Ioc (0:ℝ) 1, logSide n^q ≤ ρ*V n →
        |u n| * (markedFlux s ρ n - Pin.mean s ρ n 0) ≤ 2 := by
  filter_upwards [choose_short,snap_reorders,Marks.winding_slow,eventually_gt_atTop 0]
    with s c r w hs
  intro u l
  obtain ⟨R,k,a,_⟩ := r
  have t : Polylog (fun n => ∫ ω, Phi s n ω ∂law 3 s) := by simpa only [pow_one] using w 1
  obtain ⟨Q,M,h,d,z⟩ := c _ l.abs k R a
  obtain ⟨q,e⟩ := (l.abs.mul h).mul t
  refine ⟨q,?_⟩
  filter_upwards [e,d,z.eventually (ge_mem_nhds zero_lt_one)] with n y i v
  intro ρ hp j
  let m := ∫ ω, Phi s n ω ∂law 3 s
  have o : |u n| * Q n * m ≤ ρ*V n := (le_abs_self _).trans (y.2.trans j)
  have b : |u n| * (Q n * (1/(ρ*V n)) * m) ≤ 1 := by
    rw [mul_right_comm,← mul_div_assoc,mul_one,← mul_div_assoc,div_le_one
      (mul_pos hp.1 (V_pos n)),← mul_assoc]
    exact o
  have p := mul_le_mul_of_nonneg_left (void_cap hs hp i.1 i.2.2) (abs_nonneg (u n))
  unfold m at b
  linarith only [v,p,b]

theorem net_payment :
    ∀ᶠ s : ℝ in atTop, ∀ u : ℕ → ℝ, Polylog u →
      ∃ q : ℕ, ∀ᶠ n in atTop, ∀ ρ ∈ Set.Ioc (0:ℝ) 1, logSide n^q ≤ ρ*V n →
        |u n| * (netMean s ρ n 0 / V n) ≤ 3 := by
  filter_upwards [void_payment,net_moments,winding_count_slow,eventually_gt_atTop 0]
    with s b a w hs
  intro u l
  obtain ⟨i,c⟩ := a 1
  let D := fun n => 1 + logSide n^i + ∫ ω, windCount s n ω ∂law 3 s
  have d : Polylog D := ((slow_const 1).add (slow_log.pow i)).add w
  obtain ⟨q,e⟩ := b _ (l.abs.mul ((d.mul l.abs).pow 2))
  refine ⟨q,?_⟩
  filter_upwards [c,e] with n f g
  have z := integral_nonneg (μ := law 3 s) (fun ω => (windCount_bounds s n ω).1)
  have y := logSide_nn n
  have h : 0 < D n := by unfold D; positivity
  intro ρ hp j
  have i := g ρ hp j
  rw [abs_of_nonneg (by positivity : 0 ≤ |u n| * (D n * |u n|)^2)] at i
  have k := mean_trade hs (abs_nonneg (u n)) h (n := n) (fun P =>
    add_le_add ((f P 0).trans (le_add_of_nonneg_left zero_le_one)) le_rfl) ρ
  linarith only [i,k]


theorem reach_slow (b : 100000 ≤ B) (j : ℕ) :
    Polylog (fun n => size (reach B (testLevel n+j))) := by
  apply size_small
  refine (offset_small B (j+3)).mono (Eventually.of_forall fun n => ?_)
  rw [abs_of_nonneg (Nat.cast_nonneg _),show Wind.offset (j+3) (testLevel n) =
    testLevel n+j+6 by unfold Wind.offset; omega]
  exact Nat.cast_le.mpr (reach_fit b _)

theorem network_slow (b : 100000 ≤ B) (r : ℕ) (s p : ℝ) :
    Polylog (network B r s p) := by
  have c : Polylog (fun n => size (reach B (testLevel n))) := reach_slow b 0
  have l : Polylog (fun n => siteBudget B (testLevel n) (32*s/p) p) :=
    ((slow_const 8).mul ((slow_const (16*pathFactor B^2)).mul c)).mul (slow_const _)
  have t : Polylog (fun n => meanLoss (fineLevel n)) :=
    (slow_const 2).mul (((fine_small.pow 2).mul (slow_const 144)).add
      (((slow_const 864).mul (fine_small.pow 2)).add (slow_const 6912)))
  have z : Polylog (fun n => size (reach B (testLevel n+1+r))) := by
    simp only [Nat.add_assoc]
    exact reach_slow b (1+r)
  have h : Polylog (fun n => hubCost B (testLevel n+1+r) (32*s/p) (ceilingW n) p) :=
    (slow_const 12).mul (((z.mul ((slow_const 2).add (slow_log.pow 2))).div (slow_const p⁻¹)).add
      (slow_const _))
  exact (slow_const 2).mul ((t.mul l).add h)



end Conduct
end Gap

end PD3
