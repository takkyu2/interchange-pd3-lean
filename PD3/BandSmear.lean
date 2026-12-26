module

public import PD3.BandClip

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

open Tent
variable {A M U : ℕ} {ρ : ℝ}

def smear (T : ℕ) (F : Point 3 n → ℝ) (x : Point 3 n) :=
  ∑ y, F y * Tent.weight (tor n) T x y

theorem weights (j : 0 < T) (z : 16*T ≤ side n) (x : Point 3 n) :
    ∑ y, Tent.weight (tor n) T x y = T := by
  unfold Tent.weight coef
  rw [← mul_sum,peak_mass (world n) x (by change 2*(T-1) < side n; omega),div_mul_cancel₀ _ (mass_pos j).ne']

theorem smear_square (j : 0 < T) (z : 16*T ≤ side n)
    (F : Point 3 n → ℝ) (x : Point 3 n) :
    smear T F x ^ 2 ≤ (T:ℝ) * smear T (fun y => F y^2) x := by
  have h := weighted_sq univ (Tent.weight (tor n) T x) F (fun y _ => (weight_bound j x y).1)
  rw [weights j z] at h
  simpa only [smear,mul_comm (Tent.weight (tor n) T x _)] using h

theorem smear_sum (j : 0 < T) (z : 16*T ≤ side n) (F : Point 3 n → ℝ) :
    ∑ x, smear T F x = (T:ℝ)*∑ x, F x := by
  unfold smear
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum,show (∑ y, Tent.weight (tor n) T y x) = T by
    exact (sum_congr rfl (fun y _ => weight_symmetric (world n) T y x)).trans (weights j z x)]
  exact mul_comm _ _

theorem band_square (j : 0 < T) (z : 16*T ≤ side n) (F : Point 3 n → ℝ) :
    Tent.band (tor n) F T ≤ (T:ℝ)^2 * ∑ x, F x ^ 2 := by
  refine (sum_le_sum (s := univ) fun x _ => smear_square j z F x).trans_eq ?_
  rw [← mul_sum,smear_sum j z,_root_.sq,mul_assoc]

theorem compare_band (j : 0 < T) (z : 16*T ≤ side n) (F H : Point 3 n → ℝ) :
    Tent.band (tor n) F T ≤ 2 * Tent.band (tor n) H T + 2*T^2 * ∑ y, (F y - H y)^2 := by
  rw [mul_assoc (2:ℝ)]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (band_square j z (fun y => F y - H y)) (by norm_num : (0:ℝ) ≤ 2)))
  simp only [Tent.band,mul_sum,← sum_add_distrib,sub_mul,sum_sub_distrib]
  apply sum_le_sum
  intro x _
  have q := sq_nonneg (smear T F x - 2*smear T H x)
  unfold smear at q
  nlinarith only [q]


def clippedField (s : ℝ) (n M : ℕ) (ω : Ω) :=
  selected d s n ω (clipped (physical s n ω) M)

def clippedTotal (s : ℝ) (n M T : ℕ) (ω : Ω) :=
  Tent.band (tor n) (clippedField d s n M ω) T

def localBand (s : ℝ) (n M T : ℕ) :=
  ∫ ω, clippedTotal d s n M T ω ∂law 3 s

variable (W : Finset (Point 3 n))

theorem clip_smear (j : 0 < T) (z : 16*T ≤ side n) (ω : Ω) :
    clippedTotal d s n M T ω ≤ 2 * total d s W T ω +
      2*T^2 * squared d s (absent W) (cutAt n M) ω := by
  have a := compare_band j z (clippedField d s n M ω) (field d s W ω)
  have e : (∑ y, (clippedField d s n M ω y - field d s W ω y)^2) =
      squared d s (absent W) (cutAt n M) ω :=
    sum_congr rfl (fun y _ => sub_sq_comm (clippedField d s n M ω y) (field d s W ω y))
  rw [e] at a
  exact a

theorem field_smear (j : 0 < T) (z : 16*T ≤ side n) (ω : Ω) :
    total d s W T ω ≤ 2 * clippedTotal d s n M T ω +
      2*T^2 * squared d s (absent W) (cutAt n M) ω :=
  compare_band j z (field d s W ω) (clippedField d s n M ω)

theorem clip_int (hs : 0 < s) (j : 0 < T) (z : 16*T ≤ side n) (M : ℕ) :
    Integrable (clippedTotal d s n M T) (law 3 s) := by
  have e : Measurable (clippedTotal d s n M T) := by
    unfold clippedTotal clippedField selected physical
    simp only [box_word]
    exact history_measurable s n (fun w =>
      Tent.band (tor n) (fun y =>
        ∑ x ∈ clipped (restrictBox n (Period.transact (endpoint n) w)) M,
          visits n d y.val w x.val) T)
  have q := ((total_int d (∅ : Finset (Point 3 n)) hs j).const_mul 2).add
    ((squared_integrable d s (absent ∅) (cutAt n M) hs).const_mul (2*T^2:ℝ))
  apply q.mono' e.aestronglyMeasurable
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ clippedTotal d s n M T ω from band_nonneg ..)]
  exact clip_smear d ∅ j z ω



theorem local_le (hs : 0 < s) (j : 0 < T) (z : 16*T ≤ side n) (ρ : ℝ) (M : ℕ) :
    localBand d s n M T ≤ 2 * average d W s ρ T + 2*T^2 * discrepancy d W s ρ M := by
  unfold average discrepancy
  rw [← Law.const_mul,← Law.const_mul,← Law.add]
  rw [← Law.const (chooseSet (Point 3 n) ρ) (localBand d s n M T)]
  apply Law.mono
  intro P
  have c := (total_int d (W ∪ P) hs j).const_mul 2
  have e := (squared_integrable d s (absent (W ∪ P)) (cutAt n M) hs).const_mul (2*T^2:ℝ)
  rw [← integral_const_mul,← integral_const_mul,← integral_add c e]
  exact integral_mono (clip_int d hs j z M) (c.add e) (clip_smear d _ j z)

theorem average_le (hs : 0 < s) (j : 0 < T) (z : 16*T ≤ side n) (ρ : ℝ) (M : ℕ) :
    average d W s ρ T ≤ 2 * localBand d s n M T + 2*T^2 * discrepancy d W s ρ M := by
  unfold average discrepancy localBand
  rw [← Law.const_mul,← Law.const (chooseSet (Point 3 n) ρ) (2 * ∫ ω,
    clippedTotal d s n M T ω ∂law 3 s),← Law.add]
  apply Law.mono
  intro P
  have c := (clip_int d hs j z M).const_mul 2
  have e := (squared_integrable d s (absent (W ∪ P)) (cutAt n M) hs).const_mul (2*T^2:ℝ)
  rw [← integral_const_mul,← integral_const_mul,← integral_add c e]
  exact integral_mono (total_int d (W ∪ P) hs j) (c.add e) (field_smear d _ j z)


end CurrentBand
end Gap

end PD3
