module

public import PD3.MeshRate

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace MeshLift
open Slots
set_option synthInstance.maxSize 512
variable {s : ℝ} {n : ℕ}

open Current Current.PeriodFlow

def hitProb (s : ℝ) (P : Finset (Point 3 n)) :=
  (spatialLaw s n).prob (fun π => Current.Clear π P)

theorem cover_limit (s : ℝ) (P : Finset (Point 3 n)) :
    Tendsto (fun m => (joint (gates n s m)).prob (fun w => Clear (turn (table n s m) w) P))
      atTop (𝓝 (hitProb s P)) :=
  mesh_score s n (fun π => ind (Clear π P))
    fun _ => (abs_of_nonneg (ind_mem _).1).trans_le (ind_mem _).2

theorem sample_bound (hs : 0 < s) (d : Fin 3) {P : Finset (Point 3 n)}
    (t : P.Nonempty) (m : ℕ) :
    (joint (gates n s m)).E (sample s d P m) ≤
      (joint (gates n s m)).prob (fun w => Clear (turn (table n s m) w) P) *
      (2 * s * V n / Real.exp (-stepSize s m)) := by
  refine (spatial_pin_bound (table n s m) (gates n s m) (grounded_table hs t m)
    (fun i => rate_guard hs n m i false) (direction d)).trans ?_
  exact mul_le_mul_of_nonneg_left (rate_sum hs n m d) (Law.prob_mem _ _).1

/-- On the physical Poisson clocks at each fixed positive time, every
nonempty pin set, every direction, and all integer sides at least three.
The indicator of full coverage is retained in the arc contribution. -/
theorem physical_bound (hs : 0 < s) (d : Fin 3) {P : Finset (Point 3 n)} (t : P.Nonempty) :
    (∫ ω, actual s d P ω ∂law 3 s) ≤ hitProb s P * (2 * s * V n) := by
  have x := (cover_limit s P).mul ((tendsto_const_nhds (x := 2*s*V n)).div
    ((limit_size s).neg.rexp) (Real.exp_pos _).ne')
  simp only [neg_zero,Real.exp_zero,div_one] at x
  exact le_of_tendsto_of_tendsto (weighted_limit hs d P).2 x
    (Eventually.of_forall (sample_bound hs d t))


theorem prob_eq (s : ℝ) (P : Finset (Point 3 n)) :
    hitProb s P = (law 3 s).real {ω | Clear (physical s n ω) P} := by
  have h : MeasurableSet {ω | Clear (physical s n ω) P} :=
    measurable_event s n (fun f => Clear (restrictBox n f) P)
  rw [hitProb,Law.prob,spatial_E,← integral_indicator_one h]
  rfl

theorem cover_positive (hs : 0 < s) {P : Finset (Point 3 n)} (t : P.Nonempty) :
    0 < hitProb s P := by
  obtain ⟨w,_,k⟩ := (grounded_table hs t 0).exists_clear
  have e := (clear_iff_turn (table n s 0) w P).mp k
  let L := concatenate s (approx s (bonds 3 n) 0 w)
  have z : ∀ a ∈ L, a ∈ bonds 3 n := by
    unfold L
    rw [serial_read]
    intro a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact i.2.1.property
  have m : 0 < (law 3 s).real {ω | history s n ω = L} := by
    unfold history
    rw [Period.full_law s hs _ L z]
    positivity
  rw [prob_eq]
  refine m.trans_le (measureReal_mono ?_)
  intro ω h
  change history s n ω = L at h
  change Clear (physical s n ω) P
  rw [physical,box_word,h,restriction (σ := turn (table n s 0) w)
    (f := Period.transact (endpoint n) L) (enact 3 n s 0 (by decide) w)]
  exact e

theorem normalized_bound (hs : 0 < s) (d : Fin 3) {P : Finset (Point 3 n)} (t : P.Nonempty) :
    (∫ ω, actual s d P ω ∂law 3 s) / (V n * hitProb s P) ≤ 2 * s := by
  rw [div_le_iff₀ (mul_pos (V_pos n) (cover_positive hs t))]
  exact (physical_bound hs d t).trans_eq (by ring)


end MeshLift


end PD3
