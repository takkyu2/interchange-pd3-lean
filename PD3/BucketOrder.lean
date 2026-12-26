module

public import PD3.BucketSize

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks Separation
variable {I : Type} [Fintype I] {s η : ℝ} {n r k j l : ℕ} {ω : Ω} {y : I → Point 3 n}
  {i : I}

namespace resolved
variable [DecidableEq I]
variable (h : resolved s n r k η ω y)
include h

theorem ahead_count (a : j ≤ k) :
    ((range j).image (bucket s n ω y)).card = j := by
  rw [card_image_of_injOn,card_range]
  intro l hl t ht e
  have v := (mem_range.mp hl).trans_le a
  have w := (mem_range.mp ht).trans_le a
  rcases lt_trichotomy l t with b|b|b
  · exact False.elim ((h.bigger v b (h.within w)).ne (congrArg card e.symm))
  · exact b
  exact False.elim ((h.bigger w b (h.within v)).ne (congrArg card e))

theorem ahead_le (a : j ≤ k) (b : j ≤ l) (c : l < (loops s n ω).card)
    (e : i ∈ bucket s n ω y l) :
    (range j).image (bucket s n ω y) ⊆ above (liveSet s n ω r y)
      (order (physical s n ω) y) i := by
  intro C hc
  obtain ⟨t,f,rfl⟩ := mem_image.mp hc
  have v := (mem_range.mp f).trans_le a
  obtain ⟨u,g⟩ := h.occupied v
  refine mem_filter.mpr ⟨mem_image.mpr ⟨u,h.live v g,h.ring g⟩,?_⟩
  rw [h.ring e]
  exact h.bigger v ((mem_range.mp f).trans_le b) c

theorem ahead_eq (a : j < k) (e : i ∈ bucket s n ω y j) :
    (above (liveSet s n ω r y) (order (physical s n ω) y) i).card = j := by
  refine Eq.trans (congrArg card (Subset.antisymm ?_
    (h.ahead_le a.le (le_refl j) (h.within a) e))) (h.ahead_count a.le)
  intro C hc
  obtain ⟨g,t⟩ := mem_filter.mp hc
  obtain ⟨u,_,rfl⟩ := mem_image.mp g
  obtain ⟨l,b,c⟩ := bucket_rank s n ω y u
  rw [h.ring e,h.ring c] at t
  refine mem_image.mpr ⟨l,mem_range.mpr ?_,(h.ring c).symm⟩
  rcases lt_trichotomy l j with w|w|w
  · exact w
  · subst l; exact False.elim (lt_irrefl _ t)
  exact False.elim (t.asymm (h.bigger a w b))

theorem group_eq (a : j < k) :
    groupAt (liveSet s n ω r y) (order (physical s n ω) y) j = bucket s n ω y j := by
  ext i
  rw [groupAt,mem_filter]
  refine ⟨fun g => ?_,fun v => ⟨h.live a v,h.ahead_eq a v⟩⟩
  obtain ⟨l,b,c⟩ := bucket_rank s n ω y i
  rcases lt_trichotomy l j with w|w|w
  · exact False.elim (w.ne ((h.ahead_eq (w.trans a) c).symm.trans g.2))
  · rwa [← w]
  have z := card_le_card (h.ahead_le (show j+1 ≤ k from a) w b c)
  rw [h.ahead_count a,g.2] at z
  exact False.elim (Nat.not_succ_le_self _ z)

theorem fractions_close (i : Fin k) :
    |fractions (liveSet s n ω r y) (order (physical s n ω) y) k i - share s n ω i.val| ≤
      samplingError s n r ω y := by
  rw [fractions,byRank,h.group_eq i.isLt]
  exact bucket_weight (h.within i.isLt) y r

end resolved
end Blocks

end PD3
