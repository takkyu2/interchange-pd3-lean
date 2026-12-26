module

public import PD3.BlendApprox
public import PD3.SkewReversal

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

theorem dead_orbits (σ : State n) (P : Finset (Point 3 n)) :
    internal σ P = (dead σ P).image (orbitIn univ σ) := by
  ext U
  constructor
  · intro h
    obtain ⟨u,k⟩ := internal_iff.mp h
    obtain ⟨x,hx⟩ := k.2.1
    exact mem_image.mpr ⟨x,u hx,(k.is_orbit hx).symm⟩
  intro h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨V,⟨v,m⟩,_⟩ := one_cycle hx
  rwa [← (internal_iff.mp v).2.is_orbit m]

theorem map_internal {σ σ' g : State n} (h : Semiconj g σ σ') (P : Finset (Point 3 n)) :
    internal σ' (P.image g) = (internal σ P).image (Finset.image g) := by
  rw [dead_orbits,dead_orbits,map_dead _ _ _ h,image_image,image_image]
  refine image_congr fun x _ => ?_
  ext y
  obtain ⟨z,rfl⟩ := g.surjective y
  simp only [comp_apply,orbitIn,mem_filter,mem_univ,true_and,← (h.iterate_right _).eq,
    mem_image,g.injective.eq_iff,exists_eq_right]

theorem rotate_scatter (hs : 0 < s) (P : Finset (Point 3 n)) (d : Fin 3) :
    IdentDistrib (actualScatter s 0 (P.image (Axis.site d n))) (actualScatter s d P)
      (law 3 s) (law 3 s) := by
  let g := Axis.site d n
  let F (σ : State n) (u : Loc → Loc) :=
    scatter σ (P.image g) (fun z => (u z.val 0 : ℝ))
  have y := Axis.observation_iso hs n d F
  have l (σ : State n) (u : Loc → Loc) :
      F (Axis.perm d σ) (Axis.conjugate d u) =
        scatter σ P (fun z => (u z.val d:ℝ)) := by
    have h : Semiconj g σ (Axis.perm d σ) := fun _ => (Axis.perm_site ..).symm
    unfold F scatter cycleSquares
    rw [Pin.relabel_squares h,map_internal h,sum_image (image_injective g.injective).injOn]
    have r (z) : Axis.conjugate d u (g z).val 0 = u z.val d := by
      simp only [Axis.conjugate,comp_apply,g,Axis.site_coe,Axis.rot_twice]
      simp only [Axis.rot,Axis.first]
    simp only [sum_image g.injective.injOn,comp_def,r]
  simp only [l] at y
  exact y

theorem rotate_arcs (hs : 0 < s) (P : Finset (Point 3 n)) (d : Fin 3) :
    IdentDistrib (actualArcs s 0 (P.image (Axis.site d n))) (actualArcs s d P)
      (law 3 s) (law 3 s) := by
  let g := Axis.site d n
  let F (σ : State n) (u : Loc → Loc) :=
    arcSquares σ (P.image g) (fun z => (u z.val 0 : ℝ))
  have y := Axis.observation_iso hs n d F
  have l (σ : State n) (u : Loc → Loc) :
      F (Axis.perm d σ) (Axis.conjugate d u) =
        arcSquares σ P (fun z => (u z.val d:ℝ)) := by
    have h : Semiconj g σ (Axis.perm d σ) := fun _ => (Axis.perm_site ..).symm
    unfold F
    rw [Pin.relabel_squares h]
    congr 1
    funext z
    simp only [Axis.conjugate,comp_apply,g,Axis.site_coe,Axis.rot_twice]
    simp only [Axis.rot,Axis.first]
  simp only [l] at y
  exact y

def trialLost (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (m : ℕ)
    (w : Indices 3 n s m → Bool) := trialScatter s d P m w - trialArcs s d P m w

def lostRate (n : ℕ) (s ρ : ℝ) (d : Fin 3) (m : ℕ) :=
  (rateLaw (Point 3 n) (gates n s m) (ρ*V n)).E (fun o => trialLost s d o.1 m o.2) / V n

theorem lost_limit (hs : 0 < s) (ρ : ℝ) (n : ℕ) (d : Fin 3) :
    Tendsto (lostRate n s ρ d) atTop (𝓝 (markedFlux s ρ n - Pin.mean s ρ n 0)) := by
  let μ := chooseSet (Point 3 n) ρ
  have h : Tendsto (fun m => (rateLaw (Point 3 n) (gates n s m) (ρ*V n)).E
      (fun o => trialLost s d o.1 m o.2)) atTop
      (𝓝 (markedFlux s ρ n*V n - Pin.mean s ρ n 0*V n)) := by
    rw [arc_mean hs,markedFlux,← Law.mul_const,← Law.sub,
      ← Pin.choose_invariant ρ (Axis.site d n) (fun P =>
        Pin.flux s P * V n - ∫ ω, actualArcs s 0 P ω ∂law 3 s)]
    have x (m : ℕ) (P : Finset (Point 3 n)) :
        (joint (gates n s m)).E (trialLost s d P m) =
        (joint (gates n s m)).E (trialScatter s d P m) -
        (joint (gates n s m)).E (trialArcs s d P m) := Law.sub ..
    simp only [rateLaw,Law.pair_E,vol_eq,mul_div_cancel_right₀ _ (V_pos n).ne',
      Pin.flux,div_mul_cancel₀ _ (V_pos n).ne',x,
      fun P => (rotate_arcs hs P d).integral_eq,
      fun P => (rotate_scatter hs P d).integral_eq]
    exact tendsto_finsetSum univ fun P _ =>
      ((scatter_limit hs d P).2.sub (arcs_limit hs d P).2).const_mul (μ.mass P)
  rw [← sub_mul] at h
  simpa only [mul_div_cancel_right₀ _ (V_pos n).ne'] using! h.div_const (V n)

end Price
end Gap.Sync

end PD3
