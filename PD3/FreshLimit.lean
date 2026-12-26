module

public import PD3.FreshStep

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)
variable {c p} {P : Finset S} {g : S → S → ℝ} {F : S → ℝ → ℝ} {B : ℝ → ℝ}

omit [Fintype S] [DecidableEq S] in
theorem change_tendsto {A : ℕ → S → ℝ → ℝ}
    (h : ∀ z t, Tendsto (fun n => A n z t) atTop (𝓝 (F z t))) (a : ℝ) (z : S) (t : ℝ) :
    Tendsto (fun n => change a (A n) z t) atTop (𝓝 (change a F z t)) :=
  (h z (t+a)).sub (h z t)

omit [Fintype S] [DecidableEq S] in
theorem step_tendsto (c : Wiring S G) (p : G → Law Bool) (g : S → S → ℝ)
    {A : ℕ → S → ℝ → ℝ}
    (h : ∀ z t, Tendsto (fun n => A n z t) atTop (𝓝 (F z t))) (z : S) (t : ℝ) :
    Tendsto (fun n => stepCost c p g (A n) z t) atTop (𝓝 (stepCost c p g F z t)) :=
  tendsto_finsetSum _ fun w _ => (h (c.perm w z) (t+row c g w z)).const_mul _

omit [Fintype S] in
theorem stop_quadratic (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (g : S → S → ℝ)
    (b : quadratic (fun _ : S => B)) (n : ℕ) : quadratic (stop c p P g B n) := by
  induction n with
  | zero => simp [quadratic,change,stop]
  | succ n ih =>
    intro a d e z t
    by_cases q : z ∈ P
    · simpa only [change,stop,q,↓reduceIte] using b a d e z t
    have u : change e (change d (change a (stepCost c p g (stop c p P g B n)))) z t = 0 := by
      rw [change_step,change_step,change_step,stepCost]
      simp only [ih a d e,Law.const]
    simpa only [change,stop,q,↓reduceIte] using u

omit [Fintype S] in
theorem stop_mono (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (g : S → S → ℝ)
    (hB : ∀ t, 0 ≤ B t) (z : S) (t : ℝ) : Monotone fun n => stop c p P g B n z t := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing z t with
  | zero =>
    simp only [stop,stepCost,Law.const]
    split
    · exact hB _
    exact le_rfl
  | succ n ih =>
    simp only [stop]
    split
    · exact le_rfl
    exact (joint p).mono fun w => ih _ _

omit [Fintype S] in
theorem stop_bound (e : equation c p P g B F) {C : ℝ} (m : 0 ≤ C) (h : ∀ z t, 0 ≤ F z t + C)
    (n : ℕ) (z : S) (t : ℝ) : stop c p P g B n z t ≤ F z t + C := by
  induction n generalizing z t with
  | zero => exact h _ _
  | succ n ih =>
    rw [stop,e z t]
    split
    · exact le_add_of_nonneg_right m
    unfold stepCost
    have b := (joint p).mono fun w => ih (c.perm w z) (t+row c g w z)
    rwa [Law.add,Law.const] at b

theorem stop_tendsto (h : Grounded c p P) (e : equation c p P g B F)
    (hB : ∀ t, 0 ≤ B t) (b : quadratic (fun _ : S => B)) (q : quadratic F)
    {C : ℝ} (m : 0 ≤ C) (r : ∀ z t, 0 ≤ F z t + C) (z : S) (t : ℝ) :
    Tendsto (fun n => stop c p P g B n z t) atTop (𝓝 (F z t)) := by
  let A := stop c p P g B
  let H := fun x u => ⨆ n, A n x u
  have a (x u) : Tendsto (fun n => A n x u) atTop (𝓝 (H x u)) := by
    apply tendsto_atTop_ciSup (stop_mono c p P g hB x u)
    exact ⟨F x u + C,fun _ ⟨n,d⟩ => d ▸ stop_bound e m r n x u⟩
  have d : equation c p P g B H := by
    intro x u
    apply tendsto_nhds_unique ((a x u).comp (tendsto_add_atTop_nat 1))
    by_cases k : x ∈ P
    · simp only [comp_def,A,stop,k,↓reduceIte]
      exact tendsto_const_nhds
    simp only [comp_def,A,stop,k,↓reduceIte]
    exact step_tendsto c p g a x u
  have o : quadratic H := by
    intro i j k x u
    apply tendsto_nhds_unique (change_tendsto (change_tendsto (change_tendsto
      (A := A) a i) j) k x u)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (stop_quadratic c p P g b n i j k x u).symm)
  rw [← equation.unique h d e o q]
  exact a z t

end Current

end PD3
