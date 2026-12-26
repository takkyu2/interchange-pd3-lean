module

public import PD3.BlendSmooth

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
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

open Wind CurrentBand
variable {h : ℕ} {β σ δ ε : ℝ} {ok : Both n t s m → Prop}
set_option synthInstance.maxSize 1024

open Canopy
theorem dual_parts (a : Ready A l) (g : h ≤ lastLevel n) (ι α : Fin 3)
    (w : Pool.usable A l o) :
    let Q := scenePrice A.B A.k h ι (Conduct.obstacles A.p l) o
    let T := (sample A o).bareWork (electric A α o)
    ∃ x y : ℝ, dualError A l ι α h o = x + y ∧
      x^2 ≤ Q * wire A s * T ∧ y^2 ≤ netSquare ι o * network A.B A.r s A.p n * T := by
  let U := sample A o
  let u := electric A α o
  let ψ := (route A l o).1
  let F := sceneFlow ι o
  have edges (j) : U.C.edge j ∈ (tor n).edges := mem_image.mpr ⟨j.2.1,mem_univ _,rfl⟩
  have thin := sample_thin a w
  have plan := chosen a w
  obtain ⟨r,t,e,b,n₀,d,c,hs,hp,hf,hq,l',ord⟩ := a
  have p := port_tail (world n) r t (by omega) plan.1 c (U.potentialAt u) F U.x d (top_fine n) g
  have idle := adjusted_idle U thin (direction α)
  have h₀ : 0 ≤ 32*s/A.p := by positivity
  have p' := p.trans (mul_le_mul_of_nonneg_left (thin.wire_grid u h₀ ord idle)
    (test_price_nn ..))
  rw [Harmonic.barriers_base (Harmonic.many_pins w.1),← mul_assoc _ (8*Probe.wireLoss _ _)] at p'
  have q := net_mean (world n) U r t (by omega) b hq edges plan.2 (sectioned_table n₀ ι U rfl) u
    (potential_zero (U.bare_grounded thin.active) _) plan.1 (top_fine n) thin idle w.1.2.2
    h₀ ord U.x
  have z : U.current (direction ι) = F := Harmonic.flow_base (Harmonic.many_pins w.1) A.p ι
  rw [z] at q
  refine ⟨_,_,?_,p',q⟩
  have m : (fun y => Pool.anchor A l α (o,y)) = U.potentialAt u ∘ ψ := by
    ext y
    exact ite_eq_left w
  rw [dualError,m]
  simp only [liveFlow,ite_eq_left w,Tent.truncated,mul_sub,sum_sub_distrib,comp_apply,double]
  unfold F U u ψ
  ring

theorem dual_remainder (a : Ready A l) (g : h ≤ lastLevel n)
    (d : 0 < δ) (ι α : Fin 3) (o : draw n s m) :
    2*δ * |dualError A l ι α h o| ≤
      8*δ^2 * payoff A.B A.r A.k A.p (ceilingW n) l α o +
      scenePrice A.B A.k h ι (Conduct.obstacles A.p l) o * wire A s +
      netSquare ι o * network A.B A.r s A.p n := by
  have hs := a.2.2.2.2.2.2.2.1
  have hp := a.2.2.2.2.2.2.2.2.1
  have mn : 0 ≤ ceilingW n := by unfold ceilingW; positivity
  have z₁ := payoff_nn A.B A.r A.k hs hp mn l α o
  have z₂ : 0 ≤ scenePrice A.B A.k h ι (Conduct.obstacles A.p l) o * wire A s :=
    mul_nonneg (test_price_nn ..) (by unfold wire Probe.wireLoss; positivity)
  have z₃ : 0 ≤ netSquare ι o * network A.B A.r s A.p n :=
    mul_nonneg (sq_nonneg _) (netCost_nn _ _ _ _ (by positivity) mn hp)
  by_cases w : Pool.usable A l o
  · obtain ⟨x,y,e,b,c⟩ := dual_parts a g ι α w
    have nn := (sample A o).bare_nonneg (electric A α o)
    rw [e]
    refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity : 0 ≤ 2*δ)).trans ?_
    linarith only [weighted_root z₂ nn b δ,weighted_root z₃ nn c δ,
      mul_le_mul_of_nonneg_left (work_pay a w α) (sq_nonneg δ)]
  simp only [dualError,liveFlow,ite_eq_right w,zero_mul,sum_const_zero,abs_zero,mul_zero]
  exact add_nonneg (add_nonneg (by positivity) z₂) z₃
end Panel
end Gap.Sync

end PD3
