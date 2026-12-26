module

public import PD3.ArcRoot
public import PD3.RootRefresh

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks Marks Gap Gap.Wind VectorOrder
variable {s η K : ℝ} {n r k m j : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {y : I → Point 3 n}

theorem class_iff {C : Finset Loc} (h : C ∈ loops s n ω) (x : Point 3 n) :
    classAt s n ω x = C ↔ x.val ∈ C := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp h
  have e := Finset.ext_iff.mp (orbit_fiber (box_inj s n ω) (box_mem s n ω) y) x.val
  rw [mem_filter,and_iff_right x.property] at e
  exact e

theorem site_balance (a : Fin k → I) (i : Fin k) (d : i.val < (loops s n ω).card)
    (y : I → Point 3 n) (z : Point 3 n) :
    weight (starts s n k ω y) a * (pick n (cycleAt s n ω i.val)).mass z =
      weight (starts s n k ω (update y (a i) z)) a *
        (pick n (cycleAt s n ω i.val)).mass (y (a i)) := by
  have u : cycleAt s n ω i.val ∈ loops s n ω := entry_mem d
  simp only [pick_mass n (cycle_nonempty u) (loop_sub u),← class_iff u]
  by_cases e : classAt s n ω (y (a i)) = classAt s n ω z
  · have m (j : I) : classAt s n ω (update y (a i) z j) = classAt s n ω (y j) := by
      by_cases b : j = a i
      · rw [b,update_self,e]
      rw [update_of_ne b]
    rw [same_choices m k,e]
  have v : a ∈ starts s n k ω (update y (a i) z) →
      classAt s n ω z = cycleAt s n ω i.val := by
    intro h; simpa only [update_self] using start_iff.mp h i
  by_cases b : classAt s n ω (y (a i)) = cycleAt s n ω i.val
  · have w : classAt s n ω z ≠ cycleAt s n ω i.val := fun t => e (b.trans t.symm)
    rw [ite_eq_right w,mul_zero,weight,ite_eq_right (mt v w),zero_mul]
  have g : a ∉ starts s n k ω y := fun t => b (start_iff.mp t i)
  rw [ite_eq_right b,mul_zero,weight,ite_eq_right g,zero_mul]

theorem start_weighted (s : ℝ) (n k : ℕ) (ω : Ω) (a : Fin k → I)
    (F : (Fin k → Point 3 n) → ℝ) :
    (batch I (Point 3 n)).E (fun y => weight (starts s n k ω y) a * F (y ∘ a)) =
      (batch I (Point 3 n)).E (fun y => weight (starts s n k ω y) a * (roots s n k ω).E F) := by
  by_cases e : ∃ y, a ∈ starts s n k ω y
  · obtain ⟨y,h⟩ := e
    rw [Law.mul_const]
    refine selected_mean (p := fun i => pick n (cycleAt s n ω i.val)) (start_inj h)
      (fun i => site_balance a i ?_) F
    by_contra! ge
    have z : classAt s n ω (y (a i)) ∈ loops s n ω := mem_image_of_mem _ (y (a i)).property
    rw [start_iff.mp h i,cycleAt,entry_zero ge] at z
    exact not_nonempty_empty (cycle_nonempty z)
  push Not at e
  simp only [weight,ite_eq_right (e _),zero_mul]

/-- Only membership of each mark in a physical cycle is used for the
selection weights here. Neither spacing nor successful coupling is imposed. -/
theorem start_law (s : ℝ) (n k : ℕ) (ω : Ω) (F : (Fin k → Point 3 n) → ℝ) :
    (batch I (Point 3 n)).E (fun y => over (starts s n k ω y) (fun a => F (y ∘ a))) =
      (batch I (Point 3 n)).E (fun y => over (starts s n k ω y)
        (fun _ => (roots s n k ω).E F)) := by
  simp only [over_weight]
  rw [Law.sum _ univ (fun a y => weight (starts s n k ω y) a * F (y ∘ a)),
    Law.sum _ univ (fun a y => weight (starts s n k ω y) a * (roots s n k ω).E F)]
  exact sum_congr rfl fun a _ => start_weighted s n k ω a F


def rooted (s : ℝ) (n k : ℕ) (φ : Observation k → ℝ) (ω : Ω) (y : I → Point 3 n) :=
  over (starts s n k ω y) (fun a => φ (sampleAt s n k ω (y ∘ a)))

def filled (s : ℝ) (n k : ℕ) (φ : Observation k → ℝ) (ω : Ω) (y : I → Point 3 n) :=
  rooted s n k φ ω y +
    (conditional s n k φ ω - over (starts s n k ω y) (fun _ => conditional s n k φ ω))

theorem filled_mean (s : ℝ) (n k : ℕ) (φ : Observation k → ℝ) (ω : Ω) :
    drawMean I n (filled s n k φ) ω = conditional s n k φ ω := by
  unfold drawMean filled rooted conditional
  rw [Law.add,Law.sub,Law.const,start_law s n k ω (fun x => φ (sampleAt s n k ω x))]
  ring

omit [DecidableEq I] in
theorem filled_eq (h : resolved s n r k η ω y) (φ : Observation k → ℝ) :
    filled s n k φ ω y = rooted s n k φ ω y := by
  have b : (starts s n k ω y).Nonempty := choices_nonempty fun i => h.occupied i.isLt
  rw [filled,over_const b,sub_self,add_zero]

omit [DecidableEq I] in
theorem filled_bound {φ : Observation k → ℝ} {c : ℝ} (b : 0 ≤ c) (p : ∀ x, |φ x| ≤ c)
    (s : ℝ) (n : ℕ) (ω : Ω) (y : I → Point 3 n) :
    |filled s n k φ ω y| ≤ c := by
  unfold filled rooted
  rcases (starts s n k ω y).eq_empty_or_nonempty with e|h
  · simp only [e,over,sum_empty,zero_div,sub_zero,zero_add]
    exact (abs_mean _ (fun _ => p _)).trans_eq (Law.const ..)
  rw [over_const h,sub_self,add_zero]
  exact over_abs b fun _ _ => p _


end ArcRoot

end PD3
