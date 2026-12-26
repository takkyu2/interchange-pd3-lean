module

public import PD3.SurveyPinned

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Survey
open Current Current.Damped Probe
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Survey I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}

open Probe.Layout

variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}

variable {t : ℕ}

variable {d T : ℕ}

variable (U : X → I × X → ℝ)

def bundle (D : Survey I X) (s : X → X) (U : X → I × X → ℝ) (x : X) :=
  D.potentialAt (U x) ∘ s

def collected (D : Survey I X) (G : Ground X) (T : ℕ) (s : X → X) (U : X → I × X → ℝ) :=
  Tent.combine G T (bundle D s U)

def totalWork (D : Survey I X) (U : X → I × X → ℝ) := ∑ x, D.bareWork (U x)

theorem work_pos (D : Survey I X) (U : X → I × X → ℝ) : 0 ≤ totalWork D U :=
  sum_nonneg fun _ _ => D.bare_nonneg _

variable (top : Moving.Top N t) (k : ∀ x, D.Idle h (U x))
  (p : ∀ x z, z ∈ D.stops → U x z = 0) (b : D.Usable G N r d)
  (c : 0 < T) (e : T ≤ N)

include a v k

theorem energy_bundle :
    ∑ x, G.energy ∅ (bundle D s U x) ≤ spatialLoss B j R r K low * totalWork D U := by
  rw [totalWork,mul_sum]
  exact sum_le_sum fun x _ => a.grid _ v (k x)

include top p b c e

theorem mass_bundle :
    Tent.localMass G T (bundle D s U) ≤
      squareLoss B j R r t K low * (T^2+T^3/d) * totalWork D U := by
  rw [totalWork,mul_sum]
  apply sum_le_sum
  intro x _
  have n : (ball G x T).card ≤ 27*T^3 := by
    refine (C.ball_card _ _).trans ?_
    rw [show 27 = 3^3 by decide,← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have u := (losses B j R r t v.bound v.positive).2.1
  have z := anchor_nonneg B j R r t v.positive v.bound
  have l := Tent.center_pos t
  refine (a.pinned_local v (U x) top (k x) (p x) b e n).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (D.bare_nonneg _)
  rw [show 2*Tent.centerLoss t*T^2*spatialLoss B j R r K low =
    (2*Tent.centerLoss t*spatialLoss B j R r K low)*T^2 by ring]
  exact mass_scalar (by positivity) z _ _

theorem energy_collected (j₀ : 2*(T-1) < N) :
    G.energy ∅ (collected D G T s U) ≤
      productLoss B j R r t K low * (1/T+1/d) * totalWork D U := by
  have n := (losses B j R r t v.bound v.positive).2.1
  have g := a.mass_bundle v U top k p b c e
  refine (Tent.product_energy C _ c j₀).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (a.energy_bundle v U k) (by positivity))
    (mul_le_mul_of_nonneg_left g (by positivity))).trans ?_)
  rw [← mul_assoc,← mul_assoc (432/(T:ℝ)^3),← add_mul]
  exact mul_le_mul_of_nonneg_right (product_scalar n c _) (work_pos ..)

theorem mean_collected (j₀ : 2*(T-1) < N) (x : X) :
    Moving.level C (collected D G T s U) t x ^ 2 ≤
      128 * squareLoss B j R r t K low / N * totalWork D U := by
  have g := a.mass_bundle v U top k p b c e
  have y := Tent.mean_square C (collected D G T s U) x top
  have w := (Tent.sum_combine C (bundle D s U) c j₀).trans (mul_le_mul_of_nonneg_left g
    (by positivity))
  rw [← mul_assoc] at w
  have d₀ := (bundle_nonneg B j R r t v.bound v.positive).1
  have q := y.trans (mul_le_mul_of_nonneg_left (w.trans
    (mul_le_mul_of_nonneg_right (average_scalar d₀ c e (a.span_pos b)) (work_pos ..)))
    (by norm_num))
  have z : (0:ℝ) < N := by exact_mod_cast (c.trans_le e)
  rw [C.vol_eq] at q
  apply le_of_mul_le_mul_left _ (pow_pos z 3)
  exact q.trans_eq (by field_simp; ring)

end Layout

end Survey
end Gap

end PD3
