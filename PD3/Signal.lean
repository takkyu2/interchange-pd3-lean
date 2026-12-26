module

public import PD3.Profile

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {S : Finset I} {ρ : Equiv.Perm I} {b c : I → R3} {u : ℝ}

open Stein Real
variable {x : (Fin k → ℝ) → ℝ} {δ : ℝ}

variable {μ ν a : ℝ} {p q : Fin k → ℝ}
variable {M : ℝ} {G H : Fin k → Fin k → ℝ} {α : Fin k → ℝ} {β : ℝ}

def signal (μ : ℝ) (G : Fin k → Fin k → ℝ) (α : Fin k → ℝ) (β : ℝ)
    (p : Fin k → ℝ) := damp (bridgeQuad (profile μ p) G) * cos (phase α β p)

def sensitivity (α : Fin k → ℝ) (a M : ℝ) :=
  slope α + vol (Fin k) * (vol (Fin k) * (3*((2+k:ℝ)/a)*M))

theorem sensitivity_nn (α : Fin k → ℝ) (d : 0 < a) (h : 0 ≤ M) :
    0 ≤ sensitivity α a M := by
  unfold sensitivity vol
  exact add_nonneg (slope_nn _) (by positivity)

theorem signal_abs (μ : ℝ) (G : Fin k → Fin k → ℝ) (α : Fin k → ℝ) (β : ℝ)
    (p : Fin k → ℝ) : |signal μ G α β p| ≤ 1 := by
  rw [signal,abs_mul,abs_of_nonneg (damp_range _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (damp_range _).2).trans (abs_cos_le_one _)

theorem bridge_profile (x : ∀ i, |p i| ≤ 1) (y : ∀ i, |q i| ≤ 1)
    (z : ∀ i, |p i - q i| ≤ u) (r : 0 ≤ u)
    (t : ∀ i j, |G i j| ≤ M) (m : 0 ≤ M) :
    |bridgeQuad p G - bridgeQuad q G| ≤ vol (Fin k) * (vol (Fin k) * (3*u*M)) := by
  have l : 0 ≤ vol (Fin k) := Nat.cast_nonneg _
  unfold bridgeQuad
  refine sum_lip (by positivity) (fun i => sum_lip (by positivity) (fun j => ?_) univ) univ
  rw [← sub_mul,abs_mul]
  refine mul_le_mul ?_ (t i j) (abs_nonneg _) (by positivity)
  rw [sub_sub_sub_comm]
  refine (abs_sub ..).trans ?_
  rw [show 3*u = u + (u+u) by ring]
  refine add_le_add ?_ ((abs_sub_le _ (q i * p j) _).trans ?_)
  · split
    · exact z i
    · simpa using r
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (x j)).trans (z i))
    ((mul_le_of_le_one_left (abs_nonneg _) (y i)).trans (z j))

theorem signal_close (d : 0 < a) (e : a ≤ μ) (r : 0 ≤ u)
    (x : ∀ i, 0 ≤ p i) (y : ∀ i, 0 ≤ q i) (v : |μ - ν| ≤ u)
    (g : ∀ i, |p i-q i| ≤ u) (t : ∀ i j, |G i j| ≤ M) (m : 0 ≤ M)
    (α : Fin k → ℝ) (β : ℝ) :
    |signal μ G α β p - signal ν G α β q| ≤ sensitivity α a M * u := by
  have h := bridge_profile (profile_unit μ x) (profile_unit ν y)
    (profile_close d e r y v g) (by positivity) t m
  unfold signal
  refine (abs_sub_le _ (damp (bridgeQuad (profile μ p) G) * cos (phase α β q)) _).trans ?_
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (damp_range _).1]
  refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (damp_range _).2).trans
    ((abs_cos_sub_cos_le ..).trans (phase_lip g α β)))
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      ((damp_lip ..).trans h))).trans_eq ?_
  unfold sensitivity
  ring

theorem forecast_signal [Nonempty I] (S : Finset I) (ρ : Equiv.Perm I)
    (G : Fin k → Fin k → ℝ) (α : Fin k → ℝ) (β : ℝ) :
    forecast S (phase α β) G ρ =
      signal ((S.card:ℝ)/Fintype.card I) G α β (fractions S ρ k) := by
  rw [forecast,props_eq]; rfl


theorem signal_matrix (μ : ℝ) (x : ∀ i, 0 ≤ p i) (r : 0 ≤ u)
    (d : ∀ i j, |G i j-H i j| ≤ u) (α : Fin k → ℝ) (β : ℝ) :
    |signal μ G α β p - signal μ H α β p| ≤ vol (Fin k) * (vol (Fin k) * (2*u)) := by
  rw [signal,signal,← sub_mul,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
    ((damp_lip ..).trans ?_)
  have l : 0 ≤ vol (Fin k) := Nat.cast_nonneg _
  unfold bridgeQuad
  refine sum_lip (by positivity) (fun i => sum_lip (by positivity) (fun j => ?_) univ) univ
  rw [← mul_sub,abs_mul]
  refine mul_le_mul ?_ (d i j) (abs_nonneg _) (by norm_num)
  refine (abs_sub ..).trans ?_
  rw [abs_mul,show (2:ℝ) = 1+1 by norm_num]
  refine add_le_add ?_ ((mul_le_of_le_one_left (abs_nonneg _) (profile_unit μ x i)).trans
    (profile_unit μ x j))
  split
  · exact profile_unit μ x i
  simp

theorem signal_continuous (h : 0 < μ) (G : Fin k → Fin k → ℝ) (α : Fin k → ℝ) (β : ℝ) :
    Continuous (signal μ G α β) := by
  have m (x : Fin k → ℝ) : scale μ x ≠ 0 := (h.trans_le (scale_at μ x)).ne'
  have s : Continuous (scale (k := k) μ) := by unfold scale; fun_prop
  have h' (i j : Fin k) (v : ℝ) :
      (if i = j then v else 0) = (if i = j then 1 else 0) * v := by split <;> simp
  unfold signal damp bridgeQuad phase profile
  simp_rw [h' _ _ (_ / _)]
  fun_prop


end Blocks

end PD3
