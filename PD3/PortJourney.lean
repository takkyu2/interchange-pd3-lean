module

public import PD3.PortDebit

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

open Current
variable (D : Probe I X) {ψ : X → X} {Z : Finset X} {l m : List I}
  {h : I → Bool} {K q : ℝ} {u : I × X → ℝ} {z : I × X}

open Probe.Layout
variable {Y : Finset (I × X)} {f : I → ℝ} {η : X → ℕ}

def sumW (S : Schedule I X) (w : I → Bool) (d : ℕ) := ∑ x, weight S w x ^ d

def tollCost (B j r : ℕ) (Z : Finset X) (S : Schedule I X) (h w : I → Bool) :=
  capacityCost B * (sumW S w 8 + (tariff B ^ (1+r))^8 * totalTax C B j (B^r) Z (tariff B^8)) +
    2*capacityCost B * sumW S h 2

omit [DecidableEq I] in
theorem tollCost_nn (B j r : ℕ) (Z : Finset X) (S : Schedule I X) (h w : I → Bool) :
    0 ≤ tollCost C B j r Z S h w := by
  have e := total_nn C (B := B) (J := j) (R := B^r) (O := Z)
    (show 0 ≤ tariff B^8 by positivity)
  unfold tollCost capacityCost sumW
  positivity

theorem toll_paid (bp : 100000 ≤ B) (v : routes C D B J j r l K q h ψ η) :
    (∑ x, passage G B (η x+1+r) (weight D.C h) x (weight D.C D.w x)) ≤
      tollCost C B j r (canopy D G l K q (B^r) h) D.C h D.w := by
  have m := passage_total C bp (weight D.C h) (weight D.C D.w) (j := j+1+r)
    (ν := fun x => η x+1+r) (fun x => by have := (v x).1; omega)
  refine m.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) (by unfold capacityCost; positivity)) le_rfl)
  unfold totalTax
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have t := one_le_pow₀ (tariff_one (show 0 < B by omega)) (n := 8)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((v x).2.2 _ t)
    (by positivity : 0 ≤ (tariff B ^ (1+r))^8))
  rw [show η x+1+r = (1+r)+η x by omega,pow_add,mul_pow,← pow_mul (tariff B) (η x) 8,← pow_mul (tariff B) 8 (η x),
      mul_comm (η x) 8]

theorem transit_energy (g : RangeOK B N J) (a : Ample B) (m₀ : j+1+r+4 ≤ J)
    (b : 16 ≤ B^r) (hq : 0 ≤ q) (edges : ∀ i, D.C.edge i ∈ G.edges)
    (v : routes C D B J j r l K q h ψ η)
    (sec : D.Sectioned G N f) (u : I × X → ℝ)
    (thin : Thin D h p) (idle : D.Idle h u) (kn : 0 ≤ K) (o : D.C.order = l ++ m) :
    transit D f ψ u ^ 2 ≤
      tollCost C B j r (canopy D G l K q (B^r) h) D.C h D.w *
        (meterCost B K p * D.bareWork u) := by
  let O := barriers D G l K h
  let ν := fun x => η x+1+r
  have hv (x) : ν x ≤ j+1+r := by unfold ν; have := (v x).1; omega
  have bp : 0 < B := by linarith [g.base]
  let L := fun x => passage G B (ν x) (weight D.C h) x (weight D.C D.w x)
  let M := fun x => meter D G B (j+1+r) (ν x) O p u x
  have pn (x) : 0 ≤ L x := passage_nn G B (ν x) (one_weight D.C h) _ _
  have mn (x) : 0 ≤ M x := meter_nn D G bp _ _ _ thin.positive _ _
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (transit_bound C D g a m₀ b hq edges v sec u) 2).trans ?_
  refine (Probe.weighted_cauchy univ L M _ pn mn
    (fun x _ => meter_pays D bp (hv x) O thin u idle x _)).trans ?_
  exact mul_le_mul (toll_paid C D g.base v) (meter_total C D g.base hv thin u idle kn o)
    (sum_nonneg fun _ _ => mn _) (tollCost_nn ..)


theorem plan (g : RangeOK B N J) (room : j+r+7 ≤ J) (b : 16 ≤ B^r)
    (s : covered C B J 16 j (barriers D G l K h))
    (t : navigable C B J j (B^r) (canopy D G l K q (B^r) h)) :
    ∃ ψ η, placed C B J j (barriers D G l K h) ψ ∧ routes C D B J j r l K q h ψ η := by
  obtain ⟨ψ,p,v⟩ := place_near C g (by omega) s
  have m := (reach_room g (show (j+1+r)+6 ≤ J by omega)).1
  change 4*scale B (j+1+r) < N at m
  rw [ray_scale] at m
  choose η d using fun x => local_scale C g b (roof ..) (by omega) (by omega) t v x
  exact ⟨ψ,η,p,d⟩


end Conduct
end Gap

end PD3
