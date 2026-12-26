module

public import PD3.PortThin
public import PD3.PortReduce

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

variable {ν : X → ℕ}

def meter (G : Ground X) (B j k : ℕ) (O : Finset X) (p : ℝ) (u : I × X → ℝ) (x : X) :=
  12*(p⁻¹ * reduced G B k (D.bill u) x + 16*pathFactor B^2 *
    overlap G B j (fun e => e.cost O (D.potentialAt u)) x)

theorem meter_nn (G : Ground X) (b : 0 < B) (j k : ℕ) (O : Finset X) (hp : 0 < p)
    (u : I × X → ℝ) (x : X) : 0 ≤ meter D G B j k O p u x := by
  have z := reduced_nn B k G (D.bill_nonneg u) x
  have t := balance b G j O (D.potentialAt u) x
  unfold meter
  positivity

theorem meter_bound (G : Ground X) (B k : ℕ) (v : Thin D h p) (u : I × X → ℝ)
    (a : D.Idle h u) (x : X) :
    D.nearby u G (reach B k) x ^ 2 ≤
      (localSum G B k (weight D.C h) x/p) * localSum G B k (D.bill u) x := by
  have z := v.positive
  have t := Probe.weighted_cauchy (ball G x (reach B k)) (fun y => weight D.C h y / p)
    (D.bill u) (D.flux u) (fun y => div_nonneg (zero_le_one.trans (one_weight ..)) z.le)
    (D.bill_nonneg u) (fun y _ => v.flux_nn u a y)
  rw [← sum_div] at t
  exact t

theorem meter_algebra {M L F S W t c : ℝ} (a : 1 ≤ M) (b : 0 ≤ S) (d : 0 < t)
    (w : F^2 ≤ M/p*L) (s : t⁻¹*S ≤ W) :
    c^2 * (12*(F^2+S)) ≤ (c^2*t*M)*(12*(p⁻¹ * (t⁻¹*L) + W)) := by
  have e : S ≤ t * M * W := by
    have y : S ≤ t*W := by rwa [← div_eq_inv_mul,div_le_iff₀' d] at s
    rw [mul_right_comm]
    exact y.trans (le_mul_of_one_le_right (b.trans y) a)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add w e) (by norm_num : (0:ℝ) ≤ 12)) (sq_nonneg c)) ?_
  rw [mul_left_comm (p⁻¹),div_eq_mul_inv]
  apply le_of_eq
  field_simp

theorem meter_pays (b : 0 < B) (d : k ≤ j) (O : Finset X) (v : Thin D h p)
    (u : I × X → ℝ) (w : D.Idle h u) (x : X) (c : ℝ) :
    (c*Real.sqrt (travel D G B k O u x))^2 ≤
      passage G B k (weight D.C h) x c * meter D G B j k O p u x := by
  rw [mul_pow,Real.sq_sqrt (travel_nn ..)]
  have a := one_box (G := G) (E := fun e => e.cost O (D.potentialAt u)) (x := x)
    b (fun e _ => e.cost_nonneg ..) d
  refine meter_algebra (W := 16*pathFactor B^2 * overlap G B j (fun e => e.cost O (D.potentialAt u)) x) (local_one B k G (one_weight D.C h) x)
    (street_nn G B k O (D.potentialAt u) x) (pow_pos (lt_of_lt_of_le zero_lt_one (tariff_one b)) k)
    (meter_bound D G B k v u w x) ?_
  unfold street
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left a (by positivity)


def meterCost (B : ℕ) (K p : ℝ) :=
  12*(p⁻¹ * (2*capacityCost B) +
    16*pathFactor B^2 * (2*capacityCost B * (8*Probe.wireLoss K p)))

theorem meterCost_nn (B : ℕ) (r : 0 ≤ K) (z : 0 < p) :
    0 ≤ meterCost B K p := by unfold meterCost capacityCost Probe.wireLoss; positivity

include C in
theorem meter_total (b : 100000 ≤ B) (d : ∀ x, ν x ≤ j) (v : Thin D h p)
    (u : I × X → ℝ) (w : D.Idle h u) (r : 0 ≤ K) (o : D.C.order = l ++ m) :
    (∑ x, meter D G B j (ν x) (barriers D G l K h) p u x) ≤
      meterCost B K p * D.bareWork u := by
  have z := v.positive
  have s := reduced_total C b (D.bill_nonneg u) d
  rw [D.bill_sum] at s
  let E : Bond X → ℝ := fun e => e.cost (barriers D G l K h) (D.potentialAt u)
  have f := (overlap_total C b (E := E) (fun e _ => e.cost_nonneg ..) j).trans
    (mul_le_mul_of_nonneg_left (v.wire_grid u r o w) (by unfold capacityCost; positivity))
  unfold meter
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left s
    (by positivity : 0 ≤ p⁻¹)) (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 16*pathFactor B^2)))
      (by norm_num : (0:ℝ) ≤ 12)).trans_eq ?_
  unfold meterCost
  ring


end Conduct
end Gap

end PD3
