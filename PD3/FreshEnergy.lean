module

public import PD3.FreshLimit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)
def localCost (c : Wiring S G) (p : G → Law Bool) (g : S → S → ℝ) (z : S) :=
  (joint p).E (fun w => row c g w z ^ 2)

def value (u v : S → ℝ) (z : S) (t : ℝ) := (t + u z)^2 + v z

def varianceField (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (g : S → S → ℝ) :=
  green c p P (localCost c p (correct g (potential c p P g)))

def freshSecond (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (g : S → S → ℝ)
    (z : S) :=
  stepCost c p g (value (potential c p P g) (varianceField c p P g)) z 0

omit [Fintype S] [DecidableEq S] in
theorem value_step (g : S → S → ℝ) (u v : S → ℝ) (z : S) (t : ℝ) :
    stepCost c p g (value u v) z t = (t + u z)^2 +
      2*(t + u z)*drift c p (correct g u) z +
      localCost c p (correct g u) z + transition c p v z := by
  have a (w : G → Bool) :
      value u v (c.perm w z) (t + row c g w z) =
      (t + u z)^2 + 2*(t + u z)*row c (correct g u) w z +
        row c (correct g u) w z ^ 2 + v (c.perm w z) := by
    unfold row correct value
    ring
  simp only [stepCost,a,Law.add,Law.const,Law.const_mul,drift,transition,localCost]

variable {c p} {P : Finset S}

theorem value_eq (h : Grounded c p P) (g : S → S → ℝ) :
    equation c p P g (fun t => t^2) (value (potential c p P g) (varianceField c p P g)) := by
  intro z t
  by_cases e : z ∈ P
  · simp only [value,varianceField,potential_zero h g z e,green_zero h _ e,e,↓reduceIte,add_zero]
  have a : drift c p (correct g (potential c p P g)) z = 0 := centered h g z e
  rw [ite_eq_right e,value_step,a,value]
  have r : varianceField c p P g z - transition c p (varianceField c p P g) z =
      localCost c p (correct g (potential c p P g)) z := green_interior h _ e
  linarith

theorem stop_normalized (h : Grounded c p P) (g : S → S → ℝ) (z : S) :
    Tendsto (fun n => fresh c p P g (fun _ => 1) n z) atTop (𝓝 1) := by
  have e : equation c p P g (fun _ => 1) (fun _ _ => 1) := by
    intro x t
    simp [stepCost]
  have q : quadratic (fun _ : S => fun _ => 1) := by simp [quadratic,change]
  have a := step_tendsto c p g (A := stop c p P g (fun _ => 1))
    (stop_tendsto h e (fun _ => zero_le_one) q q (le_refl 0) (by simp)) z 0
  simpa only [stepCost,Law.const,fresh] using a

theorem fresh_second (h : Grounded c p P) (g : S → S → ℝ) (z : S) :
    Tendsto (fun n => fresh c p P g (fun x => x^2) n z) atTop
      (𝓝 (freshSecond c p P g z)) := by
  let v := varianceField c p P g
  let M := ∑ x, |v x|
  have b : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  refine step_tendsto c p g (A := stop c p P g (fun x => x^2))
    (stop_tendsto h (value_eq h g) (fun t => sq_nonneg _) ?_ ?_ b ?_) z 0
  · intro i j k x t
    simp only [change]
    ring
  · intro i j k x t
    simp only [change,value]
    ring
  intro x t
  have hv : |v x| ≤ M := single_le_sum (f := fun y => |v y|)
    (fun y _ => abs_nonneg _) (mem_univ x)
  change 0 ≤ (t+potential c p P g x)^2 + v x + M
  linarith [(abs_le.mp hv).1,sq_nonneg (t+potential c p P g x)]

theorem fresh_totals (h : Grounded c p P) (g : S → S → ℝ) :
    ∑ z ∈ P, freshSecond c p P g z = energy c p P g := by
  let u := potential c p P g
  let v := varianceField c p P g
  let a := localCost c p (correct g u)
  have e (z) : (if z ∈ P then freshSecond c p P g z else 0) =
      a z + transition c p v z - v z := by
    by_cases b : z ∈ P
    · rw [ite_eq_left b,freshSecond,value_step,potential_zero h g z b]
      have vz : v z = 0 := green_zero h _ b
      change _ = a z + transition c p v z - v z
      rw [vz]
      change (0+(0:ℝ))^2 + 2*(0+(0:ℝ))*_ + a z + transition c p v z = _
      ring
    rw [ite_eq_right b]
    have d : v z - transition c p v z = a z := green_interior h _ b
    linarith
  have b := sum_congr (s₁ := univ) rfl (fun z _ => e z)
  rw [sum_sub_distrib,sum_add_distrib,doubly,add_sub_cancel_right,← sum_filter] at b
  simp only [filter_mem_eq_inter,univ_inter] at b
  exact b

theorem fresh_total_limit (h : Grounded c p P) (g : S → S → ℝ) :
    Tendsto (fun n => ∑ z ∈ P, fresh c p P g (fun x => x^2) n z) atTop
      (𝓝 (energy c p P g)) := by
  rw [← fresh_totals h g]
  exact tendsto_finsetSum _ fun z _ => fresh_second h g z

/-- Pin-current energy identity, with the fresh comparison
defined by the positive-time stopping recursion and evaluated above. -/
theorem pin_current (h : Grounded c p P) {g : S → S → ℝ} (e : Conserved c g) :
    (joint p).E (arcPower c P g) + 2*(joint p).E (cyclePower c P g) =
      clearProb c p P * ∑ z ∈ P, freshSecond c p P g z := by
  rw [fresh_totals h]
  exact identity h e

end Current

end PD3
