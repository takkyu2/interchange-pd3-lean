module

public import PD3.PoolScale
public import PD3.HarmonicStage
public import PD3.PortTariff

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

include C in
omit [DecidableEq X] in
theorem passage_square (b : 100000 ≤ B) (k : ℕ) (F : X → ℝ) (x : X) :
    (passage G B k F x 1)^2 ≤
      capacityCost B * passage G B k (fun y => (F y)^2) x (tariff B^k) := by
  let S := ball G x (Conduct.reach B k)
  let t := tariff B^k
  have p := lt_of_lt_of_le zero_lt_one (tariff_one (show 0 < B by omega))
  have l : 0 < t := pow_pos p k
  have e : (S.card:ℝ) ≤ capacityCost B * t := by
    rw [mul_comm,← div_le_iff₀' l,div_eq_inv_mul]
    have m : (S.card:ℝ) ≤ size (Conduct.reach B k) := by unfold size; exact_mod_cast C.ball_card x _
    exact (mul_le_mul_of_nonneg_left m (by positivity)).trans ((size_le b k).trans
      (mul_le_of_le_one_right (by unfold capacityCost; positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))))
  have h : (∑ y ∈ S, F y)^2 ≤ (S.card:ℝ) * ∑ y ∈ S, F y ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) F
  have g := h.trans (mul_le_mul_of_nonneg_right e (sum_nonneg fun _ _ => sq_nonneg _))
  unfold passage localSum
  unfold S t at g
  linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg (tariff B^k))]

def loadSum (B j r : ℕ) (Z : Finset X) (S : Schedule I X) (h : I → Bool) :=
  capacityCost B * (capacityCost B *
    (2 * ((tariff B^(1+r))^8 * totalTax C B j (B^r) Z (tariff B^8))) +
    2 * capacityCost B * sumW S h 4)

omit [DecidableEq I] in
theorem load_nn (B j r : ℕ) (Z : Finset X) (S : Schedule I X) (h : I → Bool) :
    0 ≤ loadSum C B j r Z S h := by
  have a := total_nn C (B := B) (J := j) (R := B^r) (O := Z)
    (show 0 ≤ tariff B^8 by positivity)
  unfold loadSum capacityCost sumW
  positivity

theorem load_total (b : 100000 ≤ B) (v : routes C D B J j r l K q h ψ η) :
    (∑ x, (passage G B (η x+1+r) (weight D.C h) x 1)^2) ≤
      loadSum C B j r (canopy D G l K q (B^r) h) D.C h := by
  let ν x := η x+1+r
  have w := passage_total C b (fun x => weight D.C h x ^ 2)
    (fun x => tariff B^(ν x)) (j := j+1+r) (ν := ν)
    (by intro x; have := (v x).1; unfold ν;omega)
  have t : (∑ x, (tariff B^(ν x))^8) ≤ (tariff B^(1+r))^8 *
      totalTax C B j (B^r) (canopy D G l K q (B^r) h) (tariff B^8) := by
    unfold totalTax
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have p := one_le_pow₀ (tariff_one (show 0 < B by omega)) (n := 8)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((v x).2.2 _ p)
      (by positivity : 0 ≤ (tariff B ^ (1+r))^8))
    unfold ν
    rw [show η x+1+r = (1+r)+η x by omega,pow_add,mul_pow,← pow_mul (tariff B) (η x) 8,
      ← pow_mul (tariff B) 8 (η x),mul_comm (η x) 8]
  have u : 0 ≤ capacityCost B := by unfold capacityCost; positivity
  refine (sum_le_sum (s := univ) fun x _ =>
    passage_square C b (ν x) (weight D.C h) x).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (w.trans (add_le_add ?_ ?_)) u
  · rw [two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add t t) u
  unfold sumW
  simp only [← pow_mul,show 2*2 = 4 by decide,le_refl]

theorem cut_algebra {d t e v : ℝ} (h : 0 < d) (a : 0 ≤ t) (b : 0 ≤ e) (g : v^2 ≤ t*e) :
    max 0 (|v| - 1/d^3) ≤ d*(e+t^2) := by
  have q : 2*d*|v| ≤ d^2*e+t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg d),sq_nonneg (d^2*e-t)]
  refine max_le (by positivity) ?_
  apply le_of_mul_le_mul_left _ (pow_pos h 3)
  rw [mul_sub,mul_one_div,div_self (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left q (sq_nonneg d),sq_nonneg (d^2*t-1),
    mul_nonneg (pow_nonneg h.le 4) b,sq_nonneg (d^2*t)]

theorem neighbor_price (g : RangeOK B N J) (a : Ample B)
    (m₀ : j+1+r+4 ≤ J) (b : 16 ≤ B^r)
    (v : routes C D B J j r l K q h ψ η) (u : I × X → ℝ)
    (dy : G.dist x y ≤ 1) :
    (D.potentialAt u (ψ y) - D.potentialAt u (ψ x))^2 ≤
      localTravel D G B r l K h η u x := by
  have w := width_above (show 0 < B by linarith [g.base])
    (show 0 < B^r by omega) (η x+1)
  have z := street_pair C g a (k := η x+1+r)
    (by have := (v x).1;omega) (v x).2.1 rfl (D.potentialAt u) (y := y) (by omega)
      (y' := x) ((G.self x).trans_le (Nat.zero_le _))
  unfold localTravel Conduct.travel
  linarith only [z,sq_nonneg (D.potentialAt u (ψ y) - D.potentialAt u (ψ x)),
    sq_nonneg (D.nearby u G (Conduct.reach B (η x+1+r)) x)]

end Gap.Pool

end PD3
