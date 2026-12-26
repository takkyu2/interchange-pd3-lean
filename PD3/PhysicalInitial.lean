module

public import PD3.ScheduleInitial
public import PD3.SlowPower
public import PD3.SimpleMaximum

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap
open Slots Canopy

set_option synthInstance.maxSize 512
variable {s d t : ℝ} {n B J k j : ℕ}

def LocalTest {X : Type} (x : X) (m : ℕ) (H : Equiv.Perm X → ℝ) :=
  ∀ α β : Equiv.Perm X, (∀ i ≤ m, α^[i] x = β^[i] x) → H α = H β

def between {X : Type} [Fintype X] (x : X) (a M : ℕ) (σ : Equiv.Perm X) :=
  a < (orbitIn univ σ x).card ∧ (orbitIn univ σ x).card ≤ M

def clipped {X : Type} [Fintype X] (x : X) (a M : ℕ) (H : Equiv.Perm X → ℝ)
    (σ : Equiv.Perm X) := H σ * ind (between x a M σ)

/- The weight sees only the observed prefix. The event tested against it
constrains the still unknown remaining duration. -/
set_option maxHeartbeats 600000 in
theorem physical_initial (g : RangeOK B (side n) J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/t^104) (cost : Costs B P.n t s d) (hs : 8*P.s.u ≤ s)
    (h : B^P.n ≤ side n) (le : j ≤ J) (r : 4*reach B (B^P.n) j < side n)
    {a M m : ℕ} (big : boxSize B P.n j ≤ a)
    (small : (M:ℝ) * boxSize B P.n j ≤ V n/2)
    (sparse : (M:ℝ) * capacity P.a j ≤ V n/2)
    {x : Point 3 n} {H : State n → ℝ}
    (ini : LocalTest x m H) (w₀ : ∀ σ, H σ ∈ Set.Icc (0:ℝ) 1) :
    (spatialLaw s n).E (clipped x (a+m) M H) ≤
      4 * (penalty B P.n j s d * (spatialLaw s n).E H +
        depthCost B (B^P.n) (side n) j (t^103)) := by
  let G := ground 3 n (by decide)
  let Z := chart 3 n (by decide)
  have fit := Z.fits g (by decide) (by decide) P room (P.radius ▸ h)
  have v (σ) : |H σ| ≤ 1 := (abs_of_nonneg (w₀ σ).1).trans_le (w₀ σ).2
  have r₀ := mesh_score s n (clipped x (a+m) M H) fun σ => by
    rw [clipped,abs_mul,abs_of_nonneg (ind_mem _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ind_mem _).2).trans (v σ)
  have upper := ((((mesh_score s n H v).const_mul (penalty B P.n j s d)).add_const
    (depthCost B (B^P.n) (side n) j (t^103))).add (fee_zero G s)).const_mul 4
  rw [add_zero] at upper
  apply le_of_tendsto_of_tendsto r₀ upper
  have sp : 0 < s := by linarith [P.s.up]
  filter_upwards [pace_exists (bonds 3 n) G P.s P.a hs,
    (limit_size s).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/128)),
    (limit_size s).eventually (ge_mem_nhds cost.2.1)] with z hz hq hd
  obtain ⟨pace,time,tiny⟩ := hz
  change stepSize s z ≤ 1/128 at hq
  change stepSize s z ≤ d at hd
  obtain ⟨qp,qu,sl,su,fee'⟩ := mesh_bounds G sp z (by linarith)
  let C := clockSchedule 3 n s z (by decide)
  let p := prior s (bonds 3 n) (bin z)
  have hp : (C.circuit.deck p).OnePoint P.a (Sparse G B 2) :=
    pace.onePoint fit (clock_windows 3 n s z (by decide) rfl time) tiny
  have o : C.order.map C.edge = copies (slots s z) ((sweep (bonds 3 n)).map bond) :=
    const_order _ _ _ bond
  obtain ⟨L,ln,ls,lo⟩ := copies.chunks _ _ o
  have e (i) : C.edge i ∈ G.edges :=
    mem_image.mpr ⟨i.2.1,mem_univ _,rfl⟩
  have ll (l) (hl : l ∈ L) : G.Sweep C.edge l := by
    unfold Ground.Sweep
    rw [ls l hl]
    exact cycle_edges _ _
  rw [← ln] at sl su
  rw [← vol_eq] at small sparse
  have result := schedule_initial Z C p g P room dt cost h le r e L ll lo.symm
    (equal_rate sp _ _) qp (qu.trans hq) (qu.trans hd) su sl hp big small sparse
    (x := x) (m := m) (H := fun w => H (turn C w))
    (fun v w e => ini _ _ e) (fun w => w₀ _)
  exact result.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl fee') (by norm_num))

end Gap

end PD3
