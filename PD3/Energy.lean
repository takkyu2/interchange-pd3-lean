module

public import PD3.Peak

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

theorem card_bound {s : ℝ} {n : ℕ} {ω : Ω} {C : Finset Loc} (hc : C ∈ loops s n ω) :
    (C.card:ℝ) ≤ V n := by
  rw [V,← size_eq]
  exact_mod_cast card_le_card (loop_sub hc)

theorem energy_nonneg (s : ℝ) (n : ℕ) (ω : Ω) (C : Finset Loc) : 0 ≤ energy s n ω C :=
  div_nonneg (sq_nonneg _) (V_pos n).le

theorem energy_bound {s : ℝ} {n : ℕ} {ω : Ω} {C : Finset Loc} (hc : C ∈ loops s n ω) :
    energy s n ω C ≤ C.card * peak s n 0 ω ^ 2 := by
  apply (div_le_iff₀ (V_pos n)).mpr
  calc
    _ ≤ ((C.card:ℝ) * peak s n 0 ω)^2 := sq_le_sq.mpr ((D_bound hc 0).trans (le_abs_self _))
    _ = C.card * peak s n 0 ω ^ 2 * (C.card:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (card_bound hc) (by positivity)

theorem Phi_nonneg (s : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ Phi s n ω :=
  sum_nonneg fun _ _ => energy_nonneg ..

theorem Phi_bound (s : ℝ) (n : ℕ) (ω : Ω) : Phi s n ω ≤ V n * peak s n 0 ω ^ 2 := by
  refine (sum_le_sum (s := loops s n ω) (fun _ hc => energy_bound hc)).trans_eq ?_
  rw [←sum_mul,←Nat.cast_sum,loops_card]
  rfl

theorem part_le_Phi (s : ℝ) (n : ℕ) (ω : Ω) (p : Finset Loc → Prop) [DecidablePred p] :
    (∑ C ∈ (loops s n ω).filter p, energy s n ω C) ≤ Phi s n ω :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => energy_nonneg ..)

theorem Phi_moments {s : ℝ} (hs : 0 < s) (n k : ℕ) :
    Integrable (fun ω => Phi s n ω ^ k) (law 3 s) := by
  have a := (peak_moment hs n 0 (2*k)).1.const_mul (V n ^ k)
  refine a.mono' ((measurable_Phi s n).pow_const k).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Phi_nonneg ..) _),pow_mul,←mul_pow]
  exact pow_le_pow_left₀ (Phi_nonneg ..) (Phi_bound ..) _

theorem Phi_integrable {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Integrable (Phi s n) (law 3 s) := by
  simpa only [pow_one] using Phi_moments hs n 1

theorem part_moments {s : ℝ} (hs : 0 < s) (n k : ℕ) (p : Finset Loc → Prop) [DecidablePred p] :
    Integrable (fun ω => (∑ C ∈ (loops s n ω).filter p, energy s n ω C) ^ k) (law 3 s) := by
  refine (Phi_moments hs n k).mono' ((measurable_total s n p).pow_const k).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  have pos : 0 ≤ ∑ C ∈ (loops s n ω).filter p, energy s n ω C :=
    sum_nonneg fun _ _ => energy_nonneg ..
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg pos _)]
  exact pow_le_pow_left₀ pos (part_le_Phi ..) _

theorem window_integrable {s : ℝ} (hs : 0 < s) (a b : ℝ) (n : ℕ) :
    Integrable (window s a b n) (law 3 s) := by
  unfold window
  simpa only [pow_one] using part_moments hs n 1 (fun C => (C.card:ℝ)/Nm s n ∈ Set.Icc a b)

theorem short_bound (s : ℝ) (n t k r : ℕ) (hk : 0 < k) (ω : Ω) :
    shortEnergy s n t ω ^ k ≤
      (V n ^ k * ((t:ℝ)/side n) ^ r) * peak s n 0 ω ^ (2*k+r) := by
  have v := V_pos n
  have m := peak_nonneg s n 0 ω
  by_cases h : (t:ℝ) * peak s n 0 ω < side n
  · rw [short_zero h,zero_pow hk.ne']
    positivity
  have e : 1 ≤ (t:ℝ)/side n * peak s n 0 ω := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (side_pos n),one_mul]
    exact le_of_not_gt h
  have a : 0 ≤ shortEnergy s n t ω := sum_nonneg fun _ _ => energy_nonneg ..
  have b : shortEnergy s n t ω ≤ V n * peak s n 0 ω ^ 2 :=
    (part_le_Phi s n ω (fun C => C.card ≤ t)).trans (Phi_bound ..)
  refine (pow_le_pow_left₀ a b k).trans ?_
  calc
    _ ≤ (V n * peak s n 0 ω ^ 2)^k * ((t:ℝ)/side n * peak s n 0 ω)^r :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ e)
    _ = _ := by rw [pow_add,pow_mul,mul_pow,mul_pow]; ring

/-- Polynomial annihilation of the short winding contribution, with explicit
constants uniform in the side length. No independence between laps is used. -/
theorem short_moment {s : ℝ} (hs : 0 < s) (n t k r : ℕ) (hk : 0 < k) :
    (∫ ω, shortEnergy s n t ω ^ k ∂law 3 s) ≤
      (V n ^ k * ((t:ℝ)/side n) ^ r) * ((2*k+r).factorial * (V n * expBound s)) := by
  have a : Integrable (fun ω => shortEnergy s n t ω ^ k) (law 3 s) :=
    part_moments hs n k (fun C => C.card ≤ t)
  have b := peak_moment hs n 0 (2*k+r)
  have c := b.1.const_mul (V n ^ k * ((t:ℝ)/side n) ^ r)
  refine (integral_mono a c (short_bound s n t k r hk)).trans ?_
  rw [integral_const_mul]
  have v := V_pos n
  exact mul_le_mul_of_nonneg_left b.2 (by positivity)

end PD3
