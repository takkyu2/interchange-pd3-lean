module

public import PD3.BucketOrder
public import PD3.EmpiricalLaw
public import PD3.RankEnd

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks Separation VectorOrder
variable {I : Type} [Fintype I] {s η : ℝ} {n r k j l : ℕ} {ω : Ω} {y : I → Point 3 n}
  {i : I}


open Real

def phase (α : Fin k → ℝ) (β : ℝ) (p : Fin k → ℝ) :=
  β + ∑ i, α i * p i

def slope (α : Fin k → ℝ) := ∑ i, |α i|

theorem slope_nn (α : Fin k → ℝ) : 0 ≤ slope α := sum_nonneg fun _ _ => abs_nonneg _

theorem phase_lip {p q : Fin k → ℝ} {e : ℝ} (a : ∀ i, |p i - q i| ≤ e)
    (α : Fin k → ℝ) (β : ℝ) :
    |phase α β p - phase α β q| ≤ slope α * e := by
  rw [phase,phase,add_sub_add_left_eq_sub,← sum_sub_distrib,slope,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (a i) (abs_nonneg _)

def observed (s : ℝ) (n : ℕ) (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) (ω : Ω) :=
  cos ((∑ i, scalar (ζ i) (terminal s n ω i.val)) +
    phase α β (fun i => share s n ω i.val))

theorem observed_int (s : ℝ) (n : ℕ) (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    Integrable (observed s n ζ α β) (law 3 s) := by
  have a : Measurable (observed s n ζ α β) := by
    unfold observed scalar phase
    have u (i : Fin k) := terminal_meas s n i.val
    have v (i : Fin k) := share_meas s n i.val
    fun_prop
  exact (integrable_const (1:ℝ)).mono' a.aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

namespace resolved
variable (h : resolved s n r k η ω y)
include h

theorem bucket_terminal (a : j < k) :
    (fun d => ∑ i ∈ bucket s n ω y j, xVector s n ω y i d) = terminal s n ω j := by
  obtain ⟨i,b⟩ := h.occupied a
  have e : classAt s n ω (y i) = cycleAt s n ω j := (mem_filter.mp b).2
  funext d
  rw [bucket,terminal,← e,tally_eq (stable_roster h.clear).1.1]
  simp only [xVector]
  rw [receipt_cycle _ (stable_roster h.clear).1.1,D,classAt,← MeshLift.physical_orbit,
    sum_image Subtype.val_injective.injOn,Finset.sum_apply d,Int.cast_sum,sum_div]
  rfl

variable [DecidableEq I]

theorem true_total (ζ : Fin k → R3) :
    rankTotal (liveSet s n ω r y) (order (physical s n ω) y) (project ζ (xVector s n ω y)) =
      ∑ i, scalar (ζ i) (terminal s n ω i.val) := by
  refine sum_congr rfl fun i _ => ?_
  rw [byRank,h.group_eq i.isLt,sum_project,h.bucket_terminal i.isLt]

theorem true_trial (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    |observed s n ζ α β ω -
      trial (liveSet s n ω r y) (phase α β) (project ζ (xVector s n ω y))
        (order (physical s n ω) y)| ≤ slope α * samplingError s n r ω y := by
  rw [observed,trial,h.true_total]
  refine (abs_cos_sub_cos_le ..).trans ?_
  rw [add_sub_add_left_eq_sub,abs_sub_comm]
  exact phase_lip h.fractions_close α β

end resolved

end Blocks

end PD3
