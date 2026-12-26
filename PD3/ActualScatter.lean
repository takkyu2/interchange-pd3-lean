module

public import PD3.ScatterLimit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace MeshLift
open Slots Current Current.PeriodFlow Grid
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m : ℕ}

open Gap Gap.Wind
variable {B J k i d t τ : ℕ} {u δ low : ℝ}

theorem sectioned_table (b : 3 ≤ n) (a : Fin 3)
    (D : Probe (Indices 3 n s m) (Point 3 n)) (c : D.C = table n s m) :
    D.Sectioned (ground 3 n (by decide)) (side n) (direction a) := by
  refine ⟨?_,outer n a,inner n a,(areas n a).1,(areas n a).2,
    (fun _ h _ y => separation b a h y),primitive_cuts c a⟩
  intro i
  rw [direction,abs_of_nonneg (ind_mem _).1]
  exact (ind_mem _).2

theorem actual_bound (b : 3 ≤ n)
    (g : RangeOK B (side n) J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ) (hs : 8*P.s.u ≤ s)
    (w : tuned B P.n i (side n) J d t τ s low)
    (A : Finset (Point 3 n)) (a : Fin 3) :
    (∫ ω, actualScatter s a A ω ∂law 3 s) ≤ flatFee (V n) B P i (side n) d t τ s δ low := by
  let G := ground 3 n (by decide)
  let Z := chart 3 n (by decide)
  have h : B^P.n ≤ side n := by
    have y := (width_room g.base P.n i).1.trans w.2.2.1
    have z := w.2.2.2.1
    omega
  have low₀ : 0 < low := w.2.2.2.2.1
  have fit := Z.fits g (by decide) (by decide) P room (P.radius ▸ h)
  have sp : 0 < s := by linarith [P.s.up]
  apply le_of_tendsto (scatter_limit sp a A).2
  filter_upwards [pace_exists (bonds 3 n) G P.s P.a hs,
    (limit_size s).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/128)),
    (limit_size s).eventually (ge_mem_nhds cost.2.1),
    (limit_size s).eventually (ge_mem_nhds low₀)] with m hm hq hd ha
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
  rw [← vol_eq]
  exact flat_energy Z S p g P room dt cost w e L ll lo.symm (equal_rate sp _ _) qp
    (qu.trans hq) (qu.trans hd) (qu.trans ha) su sl hp (sectioned_table b a) A

end MeshLift

end PD3
