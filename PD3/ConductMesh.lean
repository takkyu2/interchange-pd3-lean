module

public import PD3.ConductAxis
public import PD3.PinComparison

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Slots Current MeshLift Canopy Wind
set_option synthInstance.maxSize 512
variable {n m B J j k r i : ℕ} {s q t p d M : ℝ}

def sumTrials (n : ℕ) (s M : ℝ) (m : ℕ) :=
  (rateLaw (Point 3 n) (gates n s m) M).E fun o => trialScatter s 0 o.1 m o.2

theorem trial_lower (g : RangeOK B (side n) J)
    (A : Profile B) (room : Room A.a J k) (dt : A.a.δ = 1/t^104)
    (f : 2 ≤ t) (fit : B^A.n ≤ side n) (hs : 8*A.s.u ≤ s)
    (r₀ : j+6 ≤ J) (price : priceFactor B * (16:ℝ)^3 * ((1/t)^90)^6 ≤ 1/2)
    (risk : depthCost B 16 (side n) j 1 ≤ 1/2)
    (hp : 0 < p) (c : p ≤ 1/2) (hd : 0 < d) (ds : 4*d ≤ s)
    (tiny : 16*d ≤ (localRate t ^2)^12)
    (low : Real.exp (-(32*s/p)/2)+8*Real.exp (-(d/p)/2) ≤ (localRate t ^2)^12)
    (cap : capacity A.a j ≤ M) (hv : M ≤ V n) :
    ∀ᶠ m in atTop, floorRate B (32*s/p) p * V n ≤ 2*sumTrials n s M m := by
  let G := tor n
  have sp : 0 < s := by linarith
  have z := (world n).fits g (by decide) (by decide) A room (A.radius ▸ fit)
  have u := (reach_room g r₀).2
  rw [← vol_eq] at hv ⊢
  filter_upwards [pace_exists (bonds 3 n) G A.s A.a hs,
    (limit_size s).eventually (ge_mem_nhds hp),
    (limit_size s).eventually (ge_mem_nhds hd)] with m hm hq hr
  obtain ⟨pace,time,small⟩ := hm
  change stepSize s m ≤ p at hq
  obtain ⟨qp,qu,sl,su,_⟩ := mesh_bounds G sp m (by linarith)
  let S := table n s m
  let P := gates n s m
  have one : (S.circuit.deck P).OnePoint A.a (Sparse G B 2) :=
    pace.onePoint z (clock_windows 3 n s m (by decide) rfl time) small
  have o : S.order.map S.edge = copies (slots s m) ((sweep (bonds 3 n)).map bond) :=
    const_order _ _ _ bond
  obtain ⟨L,ln,ls,lo⟩ := copies.chunks _ _ o
  have e (i) : S.edge i ∈ G.edges := mem_image.mpr ⟨i.2.1,mem_univ _,rfl⟩
  have ll (l) (hl : l ∈ L) : G.Sweep S.edge l := by
    unfold Ground.Sweep
    rw [ls l hl]
    exact cycle_edges _ _
  rw [← ln] at sl su
  obtain ⟨W,w,⟨m',nm⟩,wl,wu⟩ := partial_sweeps S L ll lo.symm qp (qu.trans hr) (by linarith)
  have b : ∀ i, (P i).mass true = chance s m := equal_rate sp _ _
  exact (reference_lower (world n) P g A.a room f dt cap hv qp.le hp (qu.trans hq)
    c e b one L W ll lo.symm w nm su wl (by linarith) low A.ample r₀ price risk
    (fun x i => primitive 0 x u i) (move_step 0) (fun x y => unit_inc 0 x y u)).trans
    (reference_physical P S M qp.le hp (qu.trans hq) (by linarith) b _)

def markedFlux (s r : ℝ) (n : ℕ) := (chooseSet (Point 3 n) r).E (Pin.flux s)

theorem sumTrials_limit (hs : 0 < s) (n : ℕ) (M : ℝ) :
    Tendsto (sumTrials n s M) atTop (𝓝 (markedFlux s (M / V n) n * V n)) := by
  let μ := chooseSet (Point 3 n) (M / V n)
  unfold markedFlux sumTrials rateLaw
  simp only [Law.pair_E,vol_eq,← Law.mul_const,Pin.flux,div_mul_cancel₀ _ (V_pos n).ne']
  exact tendsto_finsetSum univ fun P _ => (scatter_limit hs 0 P).2.const_mul (μ.mass P)


theorem flux_lower (g : RangeOK B (side n) J)
    (A : Profile B) (room : Room A.a J k) (dt : A.a.δ = 1/t^104)
    (f : 2 ≤ t) (fit : B^A.n ≤ side n) (hs : 8*A.s.u ≤ s)
    (r₀ : j+6 ≤ J) (price : priceFactor B * (16:ℝ)^3 * ((1/t)^90)^6 ≤ 1/2)
    (risk : depthCost B 16 (side n) j 1 ≤ 1/2)
    (hp : 0 < p) (c : p ≤ 1/2) (hd : 0 < d) (ds : 4*d ≤ s)
    (tiny : 16*d ≤ (localRate t ^2)^12)
    (low : Real.exp (-(32*s/p)/2)+8*Real.exp (-(d/p)/2) ≤ (localRate t ^2)^12)
    (cap : capacity A.a j ≤ M) (hv : M ≤ V n) :
    floorRate B (32*s/p) p / 2 ≤ markedFlux s (M / V n) n := by
  have w := trial_lower g A room dt f fit hs r₀ price risk hp c hd ds tiny low cap hv
  have y := ge_of_tendsto ((sumTrials_limit (by linarith : 0 < s) n M).const_mul 2) w
  exact le_of_mul_le_mul_right (by linarith) (V_pos n)


end Conduct
end Gap

end PD3
