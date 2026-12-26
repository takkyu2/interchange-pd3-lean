module

public import PD3.RankGap
public import PD3.TallyNoise
public import PD3.OrbitRank

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks Separation
variable {I : Type} [Fintype I] {s η : ℝ} {n r k j l : ℕ} {ω : Ω} {y : I → Point 3 n}
  {i : I}

def bucket (s : ℝ) (n : ℕ) (ω : Ω) (y : I → Point 3 n) (j : ℕ) :=
  tally s n ω y (cycleAt s n ω j)

def resolved (s : ℝ) (n r k : ℕ) (η : ℝ) (ω : Ω) (y : I → Point 3 n) :=
  spaced k η (share s n ω) ∧ ((r:ℝ)/V n ≤ η) ∧ samplingError s n r ω y < min 1 η


theorem bucket_rank (s : ℝ) (n : ℕ) (ω : Ω) (y : I → Point 3 n) (i : I) :
    ∃ j < (loops s n ω).card, i ∈ bucket s n ω y j := by
  have h : classAt s n ω (y i) ∈ loops s n ω := mem_image_of_mem _ (y i).property
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp ((ranked_mem _ _).mpr h)
  have u : j < (loops s n ω).card := by rwa [← ranked_length]
  exact ⟨j,u,mem_filter.mpr ⟨mem_univ _,e.symm.trans (entry_get u).symm⟩⟩

theorem bucket_weight (a : j < (loops s n ω).card) (y : I → Point 3 n) (r : ℕ) :
    |((bucket s n ω y j).card:ℝ) / Fintype.card I - share s n ω j| ≤
      samplingError s n r ω y :=
  (tally_deviation (s := s) (n := n) (ω := ω) (entry_mem a) y).trans count_le_error

namespace resolved
variable (h : resolved s n r k η ω y)
include h

theorem clear : ¬defect (physical s n ω) y r :=
  (sampling_good (lt_of_lt_of_le h.2.2 (min_le_left ..))).1

theorem accurate : samplingError s n r ω y < η := h.2.2.trans_le (min_le_right ..)

theorem pos : 0 < η := lt_of_le_of_lt sampling_nn h.accurate

theorem large (a : j < k) : 2*η < share s n ω j :=
  (le_add_of_nonneg_left (share_nonneg ..)).trans_lt (h.1 j a)

theorem within (a : j < k) : j < (loops s n ω).card := by
  by_contra! e
  have z := h.large a
  rw [share_pad e] at z
  linarith only [z,h.pos]

theorem active (a : j < k) : r < (cycleAt s n ω j).card := by
  have e : (r:ℝ) / V n < share s n ω j :=
    h.2.1.trans_lt (by linarith only [h.large a,h.pos])
  exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right (V_pos n)).mp e)

theorem occupied (a : j < k) : (bucket s n ω y j).Nonempty := by
  have b := abs_le.mp (bucket_weight (h.within a) y r)
  by_contra f
  rw [not_nonempty_iff_eq_empty.mp f,card_empty,Nat.cast_zero,zero_div] at b
  linarith only [b.1,h.large a,h.accurate,h.pos]

theorem live (a : j < k) : bucket s n ω y j ⊆ liveSet s n ω r y :=
  tally_sub h.clear (h.active a)

theorem bigger (a : j < k) (b : j < l) (c : l < (loops s n ω).card) :
    (bucket s n ω y l).card < (bucket s n ω y j).card := by
  have u := abs_le.mp (bucket_weight (h.within a) y r)
  have v := abs_le.mp (bucket_weight c y r)
  by_contra! e
  have f := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr e)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  linarith only [u.1,v.2,h.accurate,h.1 j a,share_anti s n ω (show j+1 ≤ l from b),f]

theorem ring (a : i ∈ bucket s n ω y j) :
    ringAt (order (physical s n ω) y) i = bucket s n ω y j := by
  rw [ringAt,← tally_eq (stable_roster h.clear).1.1,(mem_filter.mp a).2]
  rfl

end resolved
end Blocks

end PD3
