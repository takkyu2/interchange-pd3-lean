module

public import PD3.ReceiptCycle

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Gap Gap.Wind Pin TraceArc MarkedCurrent PD3.Dyadic
set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] {i : I}
  {s : ℝ} {n r : ℕ} {ω : Ω} {y : I → Point 3 n} {C : Finset Loc}

abbrev liveSet (s : ℝ) (n : ℕ) (ω : Ω) (r : ℕ) (y : I → Point 3 n) :=
  roster (physical s n ω) y r

def snapped (s : ℝ) (n : ℕ) (ω : Ω) (r : ℕ) (y : I → Point 3 n) (w : ℕ → ℝ) :=
  ∑ C ∈ loops s n ω, if r < C.card ∧ (tally s n ω y C).Nonempty then
    w (tally s n ω y C).card * energy s n ω C else 0

theorem through (y : I → Point 3 n) (i : I) :
    i ∈ tally s n ω y (classAt s n ω (y i)) := mem_filter.mpr ⟨mem_univ _,rfl⟩

theorem fibre_live (d : ¬defect (physical s n ω) y r) (C : Finset Loc) :
    (liveSet s n ω r y).filter (fun i => classAt s n ω (y i) = C) =
      if r < C.card then tally s n ω y C else ∅ := by
  ext i
  by_cases h : classAt s n ω (y i) = C
  · rw [mem_filter,and_iff_left h,roster_iff d,h]
    split <;> simp_all only [tally,mem_filter,mem_univ,true_and,notMem_empty]
  split <;> simp [tally,h]

theorem tally_sub (d : ¬defect (physical s n ω) y r) (a : r < C.card) :
    tally s n ω y C ⊆ liveSet s n ω r y := by
  intro i h
  rw [liveSet,roster_iff d,(mem_filter.mp h).2]
  exact a

theorem row_closed (d : ¬defect (physical s n ω) y r) (a : r < C.card)
    (b : i ∈ tally s n ω y C) :
    ∑ j ∈ liveSet s n ω r y, kernel (order (physical s n ω) y) i j * entries s n ω y j =
      cycleEnd s n ω C := by
  have q := (stable_roster d).1.1
  have h (j : I) : Same (order (physical s n ω) y) i j ↔ classAt s n ω (y j) = C := by
    rw [← class_mem,holds _ q,class_eq,(mem_filter.mp b).2]
  have t := entry_total (s := s) (n := n) (ω := ω) q i
  rw [(mem_filter.mp b).2] at t
  rw [← t,show tally s n ω y C = (liveSet s n ω r y).filter
    (fun j => classAt s n ω (y j) = C) from (by rw [fibre_live d,ite_eq_left a]),sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [kernel,h]
  by_cases t : classAt s n ω (y j) = C <;> simp [t]

theorem snap_exact (d : ¬defect (physical s n ω) y r) (w : ℕ → ℝ) :
    moment (liveSet s n ω r y) w (order (physical s n ω) y) (entries s n ω y) =
      snapped s n ω r y w := by
  let J (i : I) := classAt s n ω (y i)
  have p (i : I) (_ : i ∈ liveSet s n ω r y) : J i ∈ loops s n ω :=
    mem_image_of_mem _ (y i).property
  rw [moment,← sum_fiberwise_of_maps_to p,snapped]
  refine sum_congr rfl fun C _ => ?_
  unfold J
  rw [fibre_live d]
  by_cases a : r < C.card
  · rw [ite_eq_left a]
    by_cases f : (tally s n ω y C).Nonempty
    · rw [ite_eq_left ⟨a,f⟩]
      obtain ⟨i,e⟩ := f
      have q := (stable_roster d).1.1
      have t := entry_total (s := s) (n := n) (ω := ω) q i
      rw [(mem_filter.mp e).2] at t
      have col (k : I) (m : k ∈ tally s n ω y C) :
          (∑ j ∈ liveSet s n ω r y,
            w (orbitIn univ (order (physical s n ω) y) k).card *
              kernel (order (physical s n ω) y) k j *
              (entries s n ω y k * entries s n ω y j)) =
          w (tally s n ω y C).card * entries s n ω y k * cycleEnd s n ω C := by
        rw [← tally_eq q,(mem_filter.mp m).2,← row_closed d a m,mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [sum_congr rfl col,← sum_mul,← mul_sum,t,← cycleEnd_sq,mul_assoc,pow_two]
    rw [ite_eq_right (mt And.right f),not_nonempty_iff_eq_empty.mp f,sum_empty]
  rw [ite_eq_right a,ite_eq_right (mt And.left a),sum_empty]

end Marks

end PD3
