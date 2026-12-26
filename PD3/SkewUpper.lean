module

public import PD3.SkewMean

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

open Panel ProbabilityTheory
variable {P : Finset (Point 3 n)} {K : ℝ} {Q : ℕ}
theorem slant_weight (s : ℝ) (P : Finset (Point 3 n)) (m : ℕ)
    (Q : Indices 3 n s m → Law Bool) (H : ℝ → ℝ) (u : ∀ z, 0 ≤ z → 0 ≤ H z) :
    (joint Q).E (fun w => H (tiltedNet s P m w) * tiltedArcs s P m w) ≤
    (joint Q).E (fun w => H (tiltedNet s P m w) * refEnergy (table n s m).circuit.wiring Q
      (face (table n s m).circuit.first P) (fieldSum n s m) w) := by
  let S := table n s m
  let R := PeriodFlow.pins S P
  let F := fieldSum n s m
  let c := S.circuit.wiring
  have f : Conserved c F := GateCharge.conserved _ 0 _
  have a (w) : arcSum (c.perm w) R F = tiltedArcs s P m w := arc_project S w P F
  have r (w) : deadFlow c R F w ^ 2 = tiltedNet s P m w := by
    rw [tiltedNet,netValue,heap,← dead_sum (table n s m) w]
    rfl
  have t := hidden_total Q R f (fun y => H (y^2)) (fun _ => u _ (sq_nonneg _))
  simp only [a,r] at t
  exact t

theorem slant_test (A : Setup) (ρ : ℝ) (H : Finset (Point 3 n) → ℝ → ℝ)
    (u : ∀ P z, 0 ≤ z → 0 ≤ H P z) :
    let μ := lot n s ρ A.p m
    μ.E (fun o => H o.1 (tiltedNet s o.1 m o.2.2) * slantZ o) ≤
      μ.E (fun o => H o.1 (tiltedNet s o.1 m o.2.2) * Panel.slantDensity A o) := by
  intro μ
  simp only [μ,experiment,Law.pair_E,flags_E]
  refine Law.mono _ fun P => Law.mono _ fun h => ?_
  simp only [slantZ,Panel.slantDensity,div_eq_mul_inv,← mul_assoc,Law.mul_const]
  exact mul_le_mul_of_nonneg_right (slant_weight s P m (Flags.rates A.p h) (H P) (u P))
    (inv_nonneg.mpr (V_pos n).le)

theorem slant_cap (A : Setup) {D : ℝ} (p : 0 ≤ ρ) (d : 0 ≤ D) :
    let μ := lot n s ρ A.p m
    μ.E (fun o => min (slantH ρ o) D * slantZ o) ≤
      μ.E (fun o => min (slantH ρ o) D * Panel.slantDensity A o) :=
  slant_test A ρ (fun _ y => min (ρ*y) D) (fun _ _ h => le_min (mul_nonneg p h) d)

def SlantUpper (s K : ℝ) (q : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ρ, Region 1 q n ρ →
    Coarse.momentAt s n true (ρ*V n) 1 1 ≤ K * Coarse.momentAt s n true (ρ*V n) 1 0 + ε * (Coarse.momentAt s n true (ρ*V n) 2 0 + 1)

theorem slant_pass (hs : 0 < s) (hp : 0 < p) (b : p ≤ 1)
    (z : ∀ᶠ m in atTop, WeakTest (lot n s ρ p m) K (ε/2) (slantH ρ) slantZ) :
    Coarse.momentAt s n true (ρ*V n) 1 1 ≤ K * Coarse.momentAt s n true (ρ*V n) 1 0 + ε * (Coarse.momentAt s n true (ρ*V n) 2 0 + 1) := by
  have x := tilted_limit hs hp b n ρ 1 1
  have y := tilted_limit hs hp b n ρ 1 0
  have t := tilted_limit hs hp b n ρ 2 0
  simp only [pow_one,pow_zero,mul_one] at x y t
  refine le_of_tendsto_of_tendsto x ((y.const_mul K).add ((t.add_const 1).const_mul ε)) ?_
  filter_upwards [z] with m a
  unfold WeakTest at a
  rwa [show 2*(ε/2) = ε by ring] at a

theorem projected_upper :
    ∀ᶠ s in atTop, ∃ K q, Physical s K ∧ SlantUpper s (2*K) q := by
  filter_upwards [slant_sharp,tilted_four] with s a c
  obtain ⟨A,β,K,k,b,y,h⟩ := a
  obtain ⟨hs,_,hp,hf,_⟩ := b.1.1
  have t : A.p ≤ 1 := by linarith
  obtain ⟨w,v,d⟩ := c
  obtain ⟨Q,j⟩ := h w v
  refine ⟨K,Q,y,fun ε z => ?_⟩
  filter_upwards [j (ε/2) (by positivity),d,(cap_big w z z)] with n u x g
  intro ρ f
  apply slant_pass hs hp t
  filter_upwards [u ρ f,x ρ A.p hp t] with m r l
  refine r (slantH ρ) slantZ ?_ l (slant_cap A f.1.1.le g.1.le)
  intro o
  exact mul_nonneg f.1.1.le (sq_nonneg _)

theorem projected_limited :
    ∀ᶠ s : ℝ in atTop, ∀ K, Physical s K → ∀ᶠ q in atTop, Coarse.Limited s true (2*K) q := by
  filter_upwards [projected_upper] with s v K h
  obtain ⟨K',q,p,a⟩ := v
  have y := Panel.physical_unique h p
  subst K'
  filter_upwards [Panel.narrow_region q] with j t ε d
  filter_upwards [t,a ε d] with n z u
  have w := u _ z
  rw [pinRate,div_mul_cancel₀ _ (V_pos n).ne'] at w
  exact w
end Price
end Gap.Sync

end PD3
