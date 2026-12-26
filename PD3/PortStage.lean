module

public import PD3.PortWeight

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Wind CurrentBand Slots MeshLift
set_option synthInstance.maxSize 512
variable {n m h : ℕ} {s q t ρ M : ℝ}

open Current
variable {d : Fin 3} {o : draw n s m} {l l' : List (Indices 3 n s m)}

variable {Y : Type} [Fintype Y] (μ : Law Y) (O₀ : Y → Finset X)

theorem fog_risk (g : RangeOK B N J) (v : 0 < B^r) (hj : j+r+6 ≤ J)
    (w : priceFactor B * ((B^r:ℕ):ℝ)^3 * p^6 ≤ 1/2)
    (z : ∀ U, Sparse G B 2 U → U.card ≤ 6*2^j →
      μ.prob (fun o => U ⊆ O₀ o) ≤ p^U.card) :
    μ.prob (fun o => ¬navigable C B J j (B^r) (O₀ o)) ≤
      depthCost B (B^r) N j 1 + depthCost B (B^r) N j 1 := by
  have n : 4 * width B (B^r) j < N := by
    have h : 4 * scale B (j+r) < N := (reach_room g hj).1
    rw [ray_scale] at h
    omega
  have k : j ≤ J := by omega
  apply Fine.prob_or μ (covered_risk C μ O₀ g v k n w z)
    (depth_risk C μ O₀ g v k zero_le_one w (fun U a b => by simpa using z U a b.le))
  intro y h
  exact or_iff_not_imp_left.mpr fun e f => h ⟨(not_not.mp e).1,f⟩

def ceilingW (n : ℕ) := 2+logSide n^2

def missed (B r n : ℕ) :=
  loss B n + (depthCost B (B^r) (side n) (testLevel n) 1 +
    depthCost B (B^r) (side n) (testLevel n) 1) + V n * Real.exp (-(logSide n^2)/2)

theorem missed_rapid (B r : ℕ) : Rapid (missed B r) := by
  have h := CurrentBand.rapid_depth B (B^r) 1
  refine rapid_sum (rapid_sum (loss_rapid B) (rapid_sum h h)) (Rapid.prod ?_ mod_volume)
  simpa only [one_div,inv_mul_eq_div,neg_div] using rapid_log_square
    (by norm_num : (0:ℝ) < 1/2) (f := fun n => logSide n^2) (Eventually.of_forall (fun _ => le_rfl))

def bounded (n : ℕ) (s : ℝ) (m : ℕ) (p : ℝ) :=
  ∀ x, (Flags.incident (table n s m) x).card*(chance s m/p) ≤ 8*s/p

theorem bounded_law (n : ℕ) (hs : 0 < s) (hp : 0 < p) : ∀ᶠ m in atTop, bounded n s m p := by
  filter_upwards [(limit_size s).eventually (ge_mem_nhds zero_lt_one)] with m hq
  let S := table n s m
  let G := tor n
  obtain ⟨qp,_,_,su,_⟩ := mesh_bounds G hs m hq
  have o : S.order.map S.edge = copies (slots s m) ((sweep (bonds 3 n)).map bond) :=
    const_order _ _ _ bond
  obtain ⟨D,ln,ls,lo⟩ := copies.chunks _ _ o
  have ll (l) (hl : l ∈ D) : G.Sweep S.edge l := by
    unfold Ground.Sweep
    rw [ls l hl]
    exact cycle_edges _ _
  rw [← ln] at su
  exact incident_cap qp.le hp D ll lo.symm su


theorem stage_risk (g : RangeOK B (side n) (Gap.level B n))
    (a : testLevel n+r+7 ≤ Gap.level B n) (u : 1 ≤ s) {δ : ℝ} (cost : Costs B r t s δ)
    (hq : 0 ≤ chance s m) (hp : 0 < p) (c : p ≤ 1/2) (b : chance s m ≤ p)
    (z : bounded n s m p) (k : 4*(8*s/p) ≤ logSide n^2)
    (w : ∀ U, Sparse (tor n) B 2 U → U.card ≤ 6*2^testLevel n →
      (lot n s ρ p m).prob (fun o => U ⊆ fog r B p l o) ≤ ((1/t)^90)^U.card) :
    (lot n s ρ p m).prob (fun o => ¬stage B r p (ceilingW n) l o) ≤ missed B r n ∧
      ∀ k h : ℕ, ∀ d : Fin 3, (lot n s ρ p m).E (scenePrice B k h d (obstacles p l)) ≤
        bill B k h n s ρ d m := by
  have y := mesh_price (ρ := ρ) g (by omega) (by linarith : 0 < s) hq hp b c l
    (price_small u cost) (fun U v t => (Law.prob_mono _ (fun o e =>
      Subset.trans e (walls_shield _ _ _ _ _ _ _ _ _))).trans (w U v t))
  refine ⟨?_,y.2⟩
  have h := fog_risk (world n) _ _ g (pow_pos (by linarith [g.base]) _)
    (by omega : testLevel n+r+6 ≤ Gap.level B n) cost.2.2.2.2.1 w
  have i := cap_event (ρ*V n) hq hp b z k
  rw [vol_eq] at i
  refine Fine.prob_or _ (Fine.prob_or _ (P := fun o => ¬light B p l o ∨
    ¬navigable (world n) B (Gap.level B n) (testLevel n) (B^r) (fog r B p l o))
    y.1 h (fun _ => id)) i ?_
  intro o e
  exact or_iff_not_imp_right.mpr fun v =>
    or_iff_not_imp_left.mpr fun b f => e ⟨not_not.mp b,f,not_not.mp v⟩


end Conduct
end Gap

end PD3
