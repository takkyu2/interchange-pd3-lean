module

public import PD3.FiniteExchange
public import PD3.SpatialLaw
public import PD3.PhysicalGap

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid Toth34.Slots Gap Gap.Canopy Two
namespace Pulse

set_option synthInstance.maxSize 512
variable {B J j j₀ R k g r n : ℕ} {s d t low : ℝ} {P : Profile B}

/-- A testing inequality on an actual permutation law. The two cuts may
use any pair of offsets before r, and the failure set is charged explicitly. -/
def Exchange {X : Type} [Fintype X] [DecidableEq X] (μ : Law (Equiv.Perm X)) (r : ℕ)
    (ε : ℝ) : Prop :=
  ∀ (test : Equiv.Perm X → Prop) (x y : X),
    (∀ π, test π → Ready π r x y) →
    ∀ F : Equiv.Perm X → ℝ, (∀ π, |F π| ≤ 1) → (∀ π, ¬test π → F π = 0) →
    (∀ (π τ : Equiv.Perm X) i j, i < r → j < r → test π → test τ →
      Flip π τ (π^[i] x) (π^[j] y) → F τ = -F π) →
    ∀ miss : Equiv.Perm X → Prop,
    (∀ π, test π → ¬miss π → ∀ (τ : Equiv.Perm X) i j, i < r → j < r →
      Flip π τ (π^[i] x) (π^[j] y) → test τ) →
    |μ.E F| ≤ μ.prob miss + ε

theorem physical_exchange (b : RangeOK B (side n) J) (room : Room P.a J k)
    (dt : P.a.δ = 1/t^104) (cost : Costs B P.n t s d) (rad : B^P.n ≤ (side n))
    (le : j ≤ J) (l₀ : j₀ ≤ J) (u : 16 ≤ B^P.n)
    (scale : width B (B^P.n) j ≤ R) (s₀ : 2*R+16 ≤ B^j₀) (inside : 16*R ≤ (side n))
    (v₀ : 0 < low) (v₁ : low ≤ 1/2) (v₂ : 0 < r) (z : 2*g ≤ r)
    (den : 1 ≤ floorRate (Point 3 n) B j₀ R P.n d) (hs : 8*P.s.u ≤ s) :
    Exchange (spatialLaw s n) r
      (error (Point 3 n) B J j j₀ R P.n r g s d low (capacity P.a J) t) := by
  intro test x y ok F f van alt miss st
  let G := ground 3 n (by decide)
  let Z := chart 3 n (by decide)
  have fit := Z.fits b (by decide) (by decide) P room (P.radius ▸ rad)
  have lt := (mesh_score s n F f).abs
  have rt := (mesh_score s n (fun π => ind (miss π))
    (by intro π; rw [abs_of_nonneg (ind_mem _).1]; exact (ind_mem _).2)).add_const
      (error (Point 3 n) B J j j₀ R P.n r g s d low (capacity P.a J) t)
  apply le_of_tendsto_of_tendsto lt rt
  have sp : 0 < s := by linarith [P.s.up]
  filter_upwards [pace_exists (bonds 3 n) G P.s P.a hs,
    (limit_size s).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/128)),
    (limit_size s).eventually (ge_mem_nhds (duration_pos cost.2.1)),
    (limit_size s).eventually (ge_mem_nhds v₀)] with m hm hq hd ha
  obtain ⟨pace,time,small⟩ := hm
  change stepSize s m ≤ 1/128 at hq
  obtain ⟨qp,qu,sl,su,_⟩ := mesh_bounds G sp m (by linarith)
  let S := clockSchedule 3 n s m (by decide)
  let p := prior s (bonds 3 n) (bin m)
  have hp : (S.circuit.deck p).OnePoint P.a (Sparse G B 2) :=
    pace.onePoint fit (clock_windows 3 n s m (by decide) rfl time) small
  have o : S.order.map S.edge = copies (slots s m) ((sweep (bonds 3 n)).map bond) :=
    const_order _ _ _ bond
  obtain ⟨L,ln,ls,lo⟩ := copies.chunks _ _ o
  have e (i) : S.edge i ∈ G.edges :=
    mem_image.mpr ⟨i.2.1,mem_univ _,rfl⟩
  have ll (l) (hl : l ∈ L) : G.Sweep S.edge l := by
    unfold Ground.Sweep
    rw [ls l hl]
    exact cycle_edges _ _
  rw [← ln] at sl su
  exact finite_exchange S p Z b room dt cost rad le l₀ u scale s₀ inside v₀ v₁ v₂ z den
    e L ll lo.symm (equal_rate sp _ _) qp (qu.trans hq) (qu.trans hd) (qu.trans ha)
    su sl hp (fun w => test (turn S w)) x y (fun _ => ok _) (fun w => F (turn S w))
    (fun _ => f _) (fun _ => van _) (fun _ _ _ _ => alt _ _ _ _)
    (fun w => miss (turn S w)) (fun _ u v _ _ _ => st _ u v _ _ _)

end Pulse

end PD3
