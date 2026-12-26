module

public import PD3.PoolAnchor

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Pool

open Toth34.Route Toth34.Grid
open Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Current
variable (D : Probe I X) {ψ : X → X} {Z : Finset X} {l m : List I}
  {h : I → Bool} {K q : ℝ} {u : I × X → ℝ} {z : I × X}

variable {η : X → ℕ}

theorem weighted_cut {d t e z f : ℝ} (h : 0 < d) (a : 0 ≤ t) (b : 0 ≤ e)
    (g : z^2 ≤ t*e) :
    max 0 (|f*z| - 1/d^7) ≤ d*(e+t^2+f^8) := by
  have q : 2*d*|f*z| ≤ d^2*e+f^2*t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs,mul_pow f]
    linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg (d*f)),sq_nonneg (d^2*e-f^2*t)]
  refine max_le (by positivity) ?_
  apply le_of_mul_le_mul_left _ (pow_pos h 7)
  rw [mul_sub,mul_one_div,div_self (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left q (pow_nonneg h.le 6),sq_nonneg (d^4*t-d^2*f^2),
    sq_nonneg (d^4*f^4-1),mul_nonneg (pow_nonneg h.le 8) b,sq_nonneg (d^4*t),sq_nonneg (d^4*f^4)]

def radiusAt (G : Ground X) (B r : ℕ) (l : List I) (K : ℝ) (h : I → Bool)
    (η : X → ℕ) (u : I × X → ℝ) (x : X) :=
  Real.sqrt (localTravel D G B r l K h η u x)

theorem radius_sq (G : Ground X) (B r : ℕ) (l : List I) (K : ℝ) (h : I → Bool)
    (η : X → ℕ) (u : I × X → ℝ) (x : X) :
    radiusAt D G B r l K h η u x ^ 2 = localTravel D G B r l K h η u x :=
  Real.sq_sqrt (Conduct.travel_nn ..)

theorem anchor_step (g : RangeOK B N J) (a : Ample B)
    (m₀ : j+1+r+4 ≤ J) (b : 16 ≤ B^r)
    (v : routes C D B J j r l K q h ψ η) (u : I × X → ℝ)
    (dy : G.dist x y ≤ 1) :
    |D.potentialAt u (ψ y) - D.potentialAt u (ψ x)| ≤ radiusAt D G B r l K h η u x := by
  refine le_of_sq_le_sq ?_ (show 0 ≤ radiusAt D G B r l K h η u x from Real.sqrt_nonneg _)
  rw [sq_abs,radius_sq]
  exact neighbor_price C D g a m₀ b v u dy

def reserve (B j r : ℕ) (l : List I) (K q p : ℝ) (h : I → Bool) (u : I × X → ℝ) :=
  meterCost B K p * D.bareWork u +
    loadSum C B j r (canopy D G l K q (B^r) h) D.C h

variable {d : ℝ}
theorem reserve_nn (B j r : ℕ) (l : List I) (kn : 0 ≤ K) (q : ℝ) (hp : 0 < p)
    (h : I → Bool) (u : I × X → ℝ) : 0 ≤ reserve C D B j r l K q p h u :=
  add_nonneg (mul_nonneg (meterCost_nn B kn hp) (D.bare_nonneg u)) (load_nn ..)

theorem radius_total (b : 100000 ≤ B) (v : routes C D B J j r l K q h ψ η)
    (thin : Thin D h p) (u : I × X → ℝ) (idle : D.Idle h u) (kn : 0 ≤ K)
    (o : D.C.order = l ++ m) (hd : 0 < d) (f : X → ℝ) :
    (∑ x, max 0 (|f x * radiusAt D G B r l K h η u x| - 1/d^7)) ≤
      d * (reserve C D B j r l K q p h u + ∑ x, f x^8) := by
  have bp : 0 < B := by omega
  let ν x := η x + 1 + r
  have hv (x) : ν x ≤ j+1+r := by unfold ν; have := (v x).1; omega
  let O := barriers D G l K h
  have w := add_le_add (meter_total C D b hv thin u idle kn o) (load_total C D b v)

  unfold reserve
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add w le_rfl) hd.le)
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => weighted_cut hd
    (passage_nn G B (ν x) (one_weight D.C h) x 1)
    (meter_nn D G bp (j+1+r) (ν x) O thin.positive u x) ?_
  have k := meter_pays (G := G) D bp (hv x) O thin u idle x 1
  rw [one_mul] at k
  exact k

theorem anchor_total (g : RangeOK B N J) (a : Ample B)
    (m₀ : j+1+r+4 ≤ J) (b : 16 ≤ B^r)
    (v : routes C D B J j r l K q h ψ η) (thin : Thin D h p) (u : I × X → ℝ)
    (idle : D.Idle h u) (kn : 0 ≤ K)
    (o : D.C.order = l ++ m) (hd : 0 < d)
    (T : X → X) (e : ∀ x, G.dist x (T x) ≤ 1) :
    (∑ x, max 0 (|D.potentialAt u (ψ (T x)) - D.potentialAt u (ψ x)| - 1/d^7)) ≤
      d * (reserve C D B j r l K q p h u + vol X) := by
  have k := radius_total C D g.base v thin u idle kn o hd (fun _ => 1)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ] at k
  exact (sum_le_sum fun x _ => max_le_max le_rfl
    (sub_le_sub ((anchor_step C D g a m₀ b v u (e x)).trans (le_abs_self _)) le_rfl)).trans k

end Gap.Pool

end PD3
