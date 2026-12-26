module

public import PD3.Paths
public import PD3.Peak
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3
open scoped BoundedContinuousFunction

/-- The default branch is used for padded ranks, whose path is identically zero. -/
def pick (n : ℕ) (C : Finset Loc) : Law (Point 3 n) :=
  if h : C.Nonempty ∧ C ⊆ sites 3 n then
    let _ : Nonempty ↥C := h.1.to_subtype
    (uniform ↥C).image fun x => ⟨x.val,h.2 x.property⟩
  else uniform (Point 3 n)

theorem pick_average (n : ℕ) {C : Finset Loc} (h : C.Nonempty) (hc : C ⊆ sites 3 n)
    (f : Loc → ℝ) :
    (pick n C).E (fun x => f x.val) = (∑ x ∈ C, f x) / C.card := by
  let _ : Nonempty ↥C := h.to_subtype
  rw [pick,dite_eq_left ⟨h,hc⟩,Law.image_E,uniform_E,vol,Fintype.card_coe]
  rw [← Finset.sum_coe_sort C f]

theorem pick_mass (n : ℕ) {C : Finset Loc} (h : C.Nonempty) (hc : C ⊆ sites 3 n)
    (x : Point 3 n) :
    (pick n C).mass x = if x.val ∈ C then (1:ℝ)/C.card else 0 := by
  have e := pick_average n h hc (fun y => if y = x.val then 1 else 0)
  simpa [Law.E,Subtype.val_injective.eq_iff,ite_div] using e

def roots (s : ℝ) (n K : ℕ) (ω : Ω) : Law (Fin K → Point 3 n) :=
  joint fun i => pick n (cycleAt s n ω i.val)

theorem roots_independent (s : ℝ) (n K : ℕ) (ω : Ω) (f : Fin K → Loc → ℝ) :
    (roots s n K ω).E (fun r => ∏ i, f i (r i).val) =
      ∏ i, (pick n (cycleAt s n ω i.val)).E (fun x => f i x.val) :=
  joint_prod (fun i : Fin K => pick n (cycleAt s n ω i.val)) (fun i x => f i x.val)

theorem roots_uniform (s : ℝ) (n K : ℕ) (ω : Ω) (i : Fin K)
    (hi : i.val < (loops s n ω).card) (f : Loc → ℝ) :
    (roots s n K ω).E (fun r => f (r i).val) =
      (∑ x ∈ cycleAt s n ω i.val, f x) / lengthAt s n ω i.val := by
  have h : cycleAt s n ω i.val ∈ loops s n ω := entry_mem hi
  rw [roots,joint_eval _ i (fun x : Point 3 n => f x.val)]
  exact pick_average _ (cycle_nonempty h) (loop_sub h) _

theorem root_support (s : ℝ) (n K : ℕ) (ω : Ω) (i : Fin K)
    (hi : i.val < (loops s n ω).card) {r : Fin K → Point 3 n}
    (hr : 0 < (roots s n K ω).mass r) : (r i).val ∈ cycleAt s n ω i.val := by
  have h : cycleAt s n ω i.val ∈ loops s n ω := entry_mem hi
  by_contra bad
  have z : (pick n (cycleAt s n ω i.val)).mass (r i) = 0 := by
    rw [pick_mass n (cycle_nonempty h) (loop_sub h),ite_eq_right bad]
  exact hr.ne' (prod_eq_zero (mem_univ i) z)

abbrev Observation (K : ℕ) := Fin K → ℝ × Trajectory

def sampleAt (s : ℝ) (n K : ℕ) (ω : Ω) (r : Fin K → Point 3 n) : Observation K :=
  fun i => (share s n ω i.val,pathAt s n ω i.val (r i).val)

def conditional (s : ℝ) (n K : ℕ) (φ : Observation K → ℝ) (ω : Ω) : ℝ :=
  (roots s n K ω).E (fun r => φ (sampleAt s n K ω r))

def testAt (s : ℝ) (n K : ℕ) (φ : Observation K → ℝ) : ℝ :=
  ∫ ω, conditional s n K φ ω ∂law 3 s

theorem conditional_meas (s : ℝ) (n K : ℕ) (φ : Observation K → ℝ) :
    Measurable (conditional s n K φ) :=
  measurable_obs s n (fun cs π l =>
    (joint fun i : Fin K => pick n (entry cs i.val)).E fun r => φ fun i =>
      (((entry cs i.val).card:ℝ)/V n, linearPath n (entry cs i.val).card
        fun k => l (π^[k] (r i).val)))

theorem conditional_integrable (s : ℝ) (n K : ℕ) (φ : Observation K →ᵇ ℝ) :
    Integrable (conditional s n K φ) (law 3 s) := by
  refine (integrable_const ‖φ‖).mono' (conditional_meas ..).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨((roots s n K ω).const (-‖φ‖)).symm.le.trans
    (Law.mono _ fun r => (abs_le.mp (φ.norm_coe_le_norm _)).1),
    (Law.mono _ fun r => (abs_le.mp (φ.norm_coe_le_norm _)).2).trans_eq (Law.const _ _)⟩

theorem testAt_normalized (s : ℝ) (n K : ℕ) : testAt s n K (fun _ => 1) = 1 := by
  simp [testAt,conditional,Law.const]

theorem observed_end {s : ℝ} {n K : ℕ} {ω : Ω} {r : Fin K → Point 3 n}
    (hr : 0 < (roots s n K ω).mass r) (i : Fin K) (d : Fin 3) :
    (sampleAt s n K ω r i).2 1 d =
      (D s n ω (cycleAt s n ω i.val) d:ℝ) / Real.sqrt (V n) := by
  by_cases h : i.val < (loops s n ω).card
  · exact path_end (root_support s n K ω i h hr) _
  simp [sampleAt,path_pad (le_of_not_gt h),D,cycleAt,entry_zero (le_of_not_gt h)]

theorem observed_energy {s : ℝ} {n K : ℕ} {ω : Ω} {r : Fin K → Point 3 n}
    (hr : 0 < (roots s n K ω).mass r) (i : Fin K) :
    ((sampleAt s n K ω r i).2 1 0)^2 = energy s n ω (cycleAt s n ω i.val) := by
  rw [observed_end hr,div_pow,Real.sq_sqrt (V_pos n).le]
  rfl

end PD3
