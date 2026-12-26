module

public import PD3.PriceWord

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)

open CurrentBand Canopy Wind Marks
namespace Price
variable {q e h i : ℕ} {β ε δ : ℝ} {w : ℕ → ℝ}
set_option synthInstance.maxSize 1024

variable {K : ℝ}

def MixedUpper (s K : ℝ) (q : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ρ, Region 1 q n ρ →
    testMoment s ρ n 1 1 ≤ K * testMoment s ρ n 1 0 + ε * (testMoment s ρ n 2 0 + 1)

theorem let_mesh_go (hs : 0 < s) (hp : 0 < p) (b : p ≤ 1)
    (z : ∀ᶠ m in atTop, WeakTest (lot n s ρ p m) K (ε/2) (trialH ρ) trialZ) :
    testMoment s ρ n 1 1 ≤ K * testMoment s ρ n 1 0 + ε * (testMoment s ρ n 2 0 + 1) := by
  have x := mixed_limit hs hp b n ρ 1 1
  have y := mixed_limit hs hp b n ρ 1 0
  have t := mixed_limit hs hp b n ρ 2 0
  simp only [pow_one,pow_zero,mul_one] at x y t
  refine le_of_tendsto_of_tendsto x ((y.const_mul K).add ((t.add_const 1).const_mul ε)) ?_
  filter_upwards [z] with m a
  unfold WeakTest at a
  rwa [show 2*(ε/2) = ε by ring] at a

theorem poisson_upper :
    ∀ᶠ s in atTop, ∃ K q, Physical s K ∧ MixedUpper s K q := by
  filter_upwards [sharp,trial_four_bound] with s a c
  obtain ⟨A,β,K,k,b,y,h⟩ := a
  obtain ⟨hs,_,hp,hf,_⟩ := b.1.1
  have t : A.p ≤ 1 := by linarith
  obtain ⟨w,v,d⟩ := c
  obtain ⟨Q,j⟩ := h w v
  refine ⟨K,Q,y,fun ε z => ?_⟩
  filter_upwards [j (ε/2) (by positivity),d,(cap_big w z z)] with n u x g
  intro ρ f
  apply let_mesh_go hs hp t
  filter_upwards [u ρ f,x ρ A.p hp t] with m r l
  refine r (trialH ρ) trialZ ?_ l (lot_capped A f.1.1.le g.1.le)
  intro o
  exact mul_nonneg f.1.1.le (sq_nonneg _)

def SparseUpper (s K : ℝ) :=
  ∀ᶠ q in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    testMoment s (pinRate q n) n 1 1 ≤ K * testMoment s (pinRate q n) n 1 0 +
      ε * (testMoment s (pinRate q n) n 2 0 + 1)

theorem mixed_upper :
    ∀ᶠ s in atTop, ∀ K, Physical s K → SparseUpper s K := by
  filter_upwards [poisson_upper] with s v K h
  obtain ⟨K',q,p,a⟩ := v
  have y := Panel.physical_unique h p
  subst K'
  filter_upwards [Panel.narrow_region q] with j t ε d
  filter_upwards [t,a ε d] with n z u
  exact u _ z

end Price
end Gap.Sync

end PD3
