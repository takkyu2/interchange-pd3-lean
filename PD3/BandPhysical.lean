module

public import PD3.BandLimit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Probe Canopy Wind

variable {J k U : ℕ} {u ρ : ℝ}

theorem physical_bound (S : Scales) (b : 3 ≤ n)
    (g : RangeOK S.B (side n) J) (P : Profile S.B) (room : Room P.a J k)
    (eq : P.n = S.m) (dt : P.a.δ = 1/u^104)
    (cost : Costs S.B S.m u S.s S.δ) (hs : 8*P.s.u ≤ S.s)
    (r : S.ready (side n) J) (y : S.withinRange (side n) T)
    (hi : capacity P.a S.i ≤ ρ * V n) (hρ : ρ ∈ Set.Icc 0 1) (hU : S.M ≤ U)
    (A : Finset (Point 3 n)) (line : Gap.diagonal (world n) S.d ⊆ A) :
    average d A S.s ρ T ≤ S.demand (V n) (side n) T (residual S.s ρ n S.M U) := by
  let G := tor n
  let Z := world n
  have j : 0 < T := (by unfold Scales.d; positivity : 0 < S.d).trans_le y.2.2
  have t : 0 < S.s := by linarith only [hs,P.s.up]
  obtain ⟨x,hx⟩ := (diagonal_nonempty Z S.d).mono line
  have hp := r.2.2.1
  have e : S.r ≤ S.d := r.2.2.2.2.2.2.1.1.trans r.2.2.2.2.2.2.2.1
  have h : S.B^P.n ≤ side n := by
    rw [eq]
    exact (width_room g.base S.m S.i).1.trans
      (e.trans (y.2.2.trans (by linarith only [y.1])))
  have fit := Z.fits g (by decide) (by decide) P room (P.radius ▸ h)
  suffices average d (insert x A) S.s ρ T ≤ S.demand (V n) (side n) T (residual S.s ρ n S.M U) by
    simpa only [insert_eq_of_mem hx] using this
  apply from_mesh d A x t ρ j
  filter_upwards [pace_exists (bonds 3 n) G P.s P.a hs,
    (limit_size S.s).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/128)),
    (limit_size S.s).eventually (ge_mem_nhds cost.2.1),
    (limit_size S.s).eventually (ge_mem_nhds hp)] with m hm hq hd ha
  obtain ⟨pace,time,small⟩ := hm
  change stepSize S.s m ≤ 1/128 at hq
  obtain ⟨qp,qu,sl,su,_⟩ := mesh_bounds G t m (by linarith)
  let D := setting A x S.s m
  have one : (D.C₀.deck D.p).OnePoint P.a (Sparse G S.B 2) :=
    pace.onePoint fit (clock_windows 3 n S.s m (by decide) rfl time) small
  have o : D.C.order.map D.C.edge =
      copies (slots S.s m) ((sweep (bonds 3 n)).map bond) := const_order _ _ _ bond
  obtain ⟨L,ln,ls,lo⟩ := copies.chunks _ _ o
  have ed (i) : D.C.edge i ∈ G.edges := mem_image.mpr ⟨i.2.1,mem_univ _,rfl⟩
  have ll (l) (hl : l ∈ L) : G.Sweep D.C.edge l := by
    unfold Ground.Sweep
    rw [ls l hl]
    exact cycle_edges _ _
  rw [← ln] at sl su
  have pk : D.PinSpan G (side n) S.r S.d :=
    D.line_span Z e (by change 4*S.d < side n; linarith only [j,y.1,y.2.2]) (line.trans (subset_insert ..))
  have rev (B : Finset (Point 3 n)) :
      (Spectrum.addPins D B).imbalance G T (direction d) ≤ Rewind.cost n S.s * stepSize S.s m :=
    Rewind.on_grid (A ∪ B) univ x D.w G d j t (by linarith)
  rw [← vol_eq] at hi
  dsimp only
  rw [← vol_eq]
  exact D.sweep_stage Z S g P room dt cost r y ed L ll lo.symm (equal_rate t _ _) qp
    (qu.trans hq) (qu.trans hd) (qu.trans ha) su sl one (sectioned_table b d D rfl)
    (Periodic.axial_table d D rfl) pk hi hρ hU le_rfl rev

end CurrentBand
end Gap

end PD3
