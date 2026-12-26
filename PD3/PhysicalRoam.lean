module

public import PD3.ScheduleRoam
public import PD3.PhysicalInitial

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap.Wind
open Slots Canopy Probe.Layout

set_option synthInstance.maxSize 512
variable {s δ u low : ℝ} {n B J k i t d M : ℕ}
set_option maxHeartbeats 650000 in
theorem physical_roam (g : RangeOK B (side n) J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ) (hs : 8*P.s.u ≤ s)
    (tp : Moving.Top (side n) t) (level : offset P.n i ≤ J)
    (sz : 16 ≤ B^P.n) (hp : 0 < low) (hb : low ≤ 1/2)
    {x : Point 3 n} {U : Finset (Point 3 n)}
    (b : ball (ground 3 n (by decide)) x (2*d) ⊆ U)
    (m : width B (B^P.n) i ≤ d) (dn : 4*d < side n)
    (line : (M:ℝ)*((2*d+1:ℕ):ℝ) ≤ V n/16) (sparse : (M:ℝ)*capacity P.a i ≤ V n/2) :
    (spatialLaw s n).prob (fun σ => roam x U M σ ∧
        (orbitIn univ σ x).card ≤ M) ≤
    4 * ((8 * anchorLoss B (offset P.n i) (B^P.n) (width B (B^P.n) i) t (32*s/low) low / d) *
      (spatialLaw s n).prob (fun σ => roam x U M σ) +
      depthCost B (B^P.n) (side n) i ((u^104)^2) + badFlags (V n) s δ low) := by
  let G := ground 3 n (by decide)
  let Z := chart 3 n (by decide)
  have h := ((width_room g.base P.n i).1.trans m).trans (show d ≤ side n by omega)
  have fit := Z.fits g (by decide) (by decide) P room (P.radius ▸ h)
  have v (P : Prop) : |ind P| ≤ 1 := (abs_of_nonneg (ind_mem _).1).trans_le (ind_mem _).2
  have r₀ := mesh_score s n (fun σ => ind (roam x U M σ ∧ (orbitIn univ σ x).card ≤ M))
    (fun _ => v _)
  have upper := ((((mesh_score s n (fun σ => ind (roam x U M σ)) (fun _ => v _)).const_mul
    (8 * anchorLoss B (offset P.n i) (B^P.n) (width B (B^P.n) i) t (32*s/low) low / d)).add_const
    (depthCost B (B^P.n) (side n) i ((u^104)^2))).add_const (badFlags (V n) s δ low)).const_mul 4
  apply le_of_tendsto_of_tendsto r₀ upper
  have sp : 0 < s := by linarith [P.s.up]
  filter_upwards [pace_exists (bonds 3 n) G P.s P.a hs,
    (limit_size s).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/128)),
    (limit_size s).eventually (ge_mem_nhds cost.2.1),
    (limit_size s).eventually (ge_mem_nhds hp)] with z hz hq hd hl
  obtain ⟨pace,time,tiny⟩ := hz
  change stepSize s z ≤ 1/128 at hq
  change stepSize s z ≤ δ at hd
  change stepSize s z ≤ low at hl
  obtain ⟨qp,qu,sl,su,fee'⟩ := mesh_bounds G sp z (by linarith)
  let C := clockSchedule 3 n s z (by decide)
  let p := prior s (bonds 3 n) (bin z)
  have one : (C.circuit.deck p).OnePoint P.a (Sparse G B 2) :=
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
  rw [← vol_eq] at line sparse
  have a := schedule_roam C p Z g P room dt cost tp level sz e L ll lo.symm
    (equal_rate sp _ _) qp (qu.trans hq) (qu.trans hd) hp hb (qu.trans hl) su sl
    one b m dn line sparse
  rw [vol_eq] at a
  exact a

end Gap.Wind

end PD3
