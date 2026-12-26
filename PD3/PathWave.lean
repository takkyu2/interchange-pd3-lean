module

public import PD3.PathBlock

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks PD3.Normal
open scoped BoundedContinuousFunction
variable {s K θ : ℝ} {k n l : ℕ} {r : Fin l → Fin k} {u : Fin l → unitInterval}
  {ζ : Fin l → R3} {α : Fin k → ℝ} {β : ℝ}

open Stein Real
variable {G : Fin l → Fin l → ℝ}

open Marks VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {b : I → R3} {p : Fin k → ℝ} {M e d g : ℝ}

variable {x : I → ℝ} {F : Reader k}

open Separation
variable {η : ℝ} {m j : ℕ} {R : ℕ → ℕ} {ω : Ω} {y : I → Point 3 n}

def bandwidth (l : ℕ) (M : ℝ) := vol (Fin l) * (vol (Fin l) * (3*M))

def response (θ : ℝ) (α : Fin k → ℝ) (l : ℕ) (M : ℝ) :=
  slope α + bandwidth l M * ((2+k:ℝ)/θ)

theorem bandwidth_nn (l : ℕ) (m : 0 ≤ M) : 0 ≤ bandwidth l M := by
  unfold bandwidth vol; positivity

theorem response_nn (α : Fin k → ℝ) (l : ℕ) (t : 0 < θ) (m : 0 ≤ M) :
    0 ≤ response θ α l M :=
  add_nonneg (slope_nn _) (mul_nonneg (bandwidth_nn _ m) (by positivity))

theorem read_sub {f : (Fin k → I) → ℝ} {z v : ℝ}
    (h : (launches S ρ k).Nonempty) (q : 0 ≤ v)
    (p : ∀ a ∈ launches S ρ k, |f a-z| ≤ v) :
    |over (launches S ρ k) f - z| ≤ v := by
  rw [← over_const h z,← over_sub]
  exact over_abs q p

theorem wave_price [Nonempty I]
    (h : Eligible g K ζ S ρ x b) (j : 1 ≤ g) (t : 0 < θ)
    (w : (launches S ρ k).Nonempty) (u₀ : ∀ i, 0 ≤ p i) (q : 0 ≤ e)
    (v : |θ - S.card / (Fintype.card I:ℝ)| ≤ e)
    (z : ∀ i, |p i - fractions S ρ k i| ≤ e)
    (m : 0 ≤ M) (c : ∀ i j, |isotropic K ζ i j| ≤ M) :
    |randomRead (oscTest r u ζ α β) S ρ x b - wave θ r u (isotropic K ζ) α β p| ≤
      response θ α l M * e + (fee (Fin l) M + bandwidth l M) * (1/g) +
        fee (Fin l) M * gaugeSum K ζ S ρ x b := by
  have f := fee_nn (Fin l) m
  have v₀ := gauge_sum_nn K ζ S ρ x b
  have s₀ := response_nn α l t m
  have s₁ := bandwidth_nn l m
  have g₀ := zero_lt_one.trans_le j
  have a₁ : ∀ i, |props S ρ k i - profile θ p i| ≤ (2+k:ℝ)/θ * e := by
    intro i
    rw [abs_sub_comm,props_eq]
    exact profile_close t le_rfl q (fraction_nn S ρ k) v z i
  rw [random_eq]
  refine read_sub w (by positivity) (fun a ha => ?_)
  refine (abs_sub_le _ _ _).trans ((add_le_add (block_phase h j ha m c)
      ((damp_sub ..).trans (add_le_add
        (prefix_form r u ha (by positivity) a₁ (profile_unit θ u₀) m c)
        (phase_lip (fun i => (abs_sub_comm ..).trans_le (z i)) α β)))).trans ?_)
  have i : 1/(S.card:ℝ) ≤ 1/g := one_div_le_one_div_of_le g₀ (by linarith only [h.1])
  have l₀ := mul_le_mul_of_nonneg_left i s₁
  unfold response bandwidth at *
  linarith only [l₀]


def qualified (g K : ℝ) (ζ : Fin l → R3)
    (s : ℝ) (n m : ℕ) (ω : Ω) (y : I → Point 3 n) : Prop :=
  Eligible g K ζ (liveSet s n ω m y) (Marks.order (physical s n ω) y)
    (xLength s n ω y) (xVector s n ω y)

theorem wave_resolved [Nonempty I] (h : resolved s n m k η ω y)
    (z : qualified g K ζ s n m ω y) (j : 1 ≤ g) (t : 0 < theta 3 s)
    (m₀ : 0 ≤ M) (c : ∀ i j, |isotropic K ζ i j| ≤ M) :
    |view s n m (randomRead (oscTest r u ζ α β)) ω y -
      wave (theta 3 s) r u (isotropic K ζ) α β (shares s n ω k)| ≤
      response (theta 3 s) α l M * samplingError s n m ω y +
        (response (theta 3 s) α l M * |theta 3 s - Nm s n / V n| +
          (fee (Fin l) M + bandwidth l M) * (1/g)) +
          fee (Fin l) M * view s n m (gaugeSum K ζ) ω y := by
  have e := (sampling_good (h.2.2.trans_le (min_le_left ..))).2
  rw [← add_assoc,← mul_add]
  refine wave_price z j t ?_ (fun i => share_nonneg ..)
    (add_nonneg sampling_nn (abs_nonneg _)) ?_ ?_ m₀ c
  · rw [launches_eq h]; exact choices_nonempty fun i => h.occupied i.isLt
  · rw [abs_sub_comm]
    exact (abs_sub_le _ (Nm s n / V n) _).trans (add_le_add e (abs_sub_comm ..).le)
  intro i
  rw [abs_sub_comm]
  exact (h.fractions_close i).trans (le_add_of_nonneg_right (abs_nonneg _))

end ArcRoot

end PD3
