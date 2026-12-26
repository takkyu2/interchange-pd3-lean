module

public import PD3.OneLeg

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real

theorem side_pos (n : ℕ) : 0 < (side n:ℝ) := by unfold side; positivity
theorem sites_nonempty (n : ℕ) : (sites 3 n).Nonempty := card_pos.mp (sites_card_pos ..)

def peak (s : ℝ) (n : ℕ) (i : Fin 3) (ω : Ω) : ℝ :=
  (sites 3 n).sup' (sites_nonempty n) fun x => |(lift s n ω x i:ℝ)|

theorem le_peak (s : ℝ) (n : ℕ) (i : Fin 3) (ω : Ω) {x : Loc} (hx : x ∈ sites 3 n) :
    |(lift s n ω x i:ℝ)| ≤ peak s n i ω :=
  le_sup' (fun x => |(lift s n ω x i:ℝ)|) hx

theorem peak_nonneg (s : ℝ) (n : ℕ) (i : Fin 3) (ω : Ω) : 0 ≤ peak s n i ω := by
  obtain ⟨x,hx⟩ := sites_nonempty n
  exact (abs_nonneg _).trans (le_peak s n i ω hx)

theorem peak_meas (s : ℝ) (n : ℕ) (i : Fin 3) : Measurable (peak s n i) :=
  history_measurable s n (fun w => (sites 3 n).sup' (sites_nonempty n)
    fun x => |(wordLift n w x i:ℝ)|)

theorem peak_exp {s : ℝ} (hs : 0 < s) (n : ℕ) (i : Fin 3) :
    Integrable (fun ω => exp (peak s n i ω)) (law 3 s) ∧
    (∫ ω, exp (peak s n i ω) ∂law 3 s) ≤ V n * expBound s := by
  let f := fun x ω => exp |(lift s n ω x i:ℝ)|
  have h (ω) : exp (peak s n i ω) ≤ ∑ x ∈ sites 3 n, f x ω := by
    obtain ⟨x,hx,e⟩ := exists_mem_eq_sup' (sites_nonempty n)
      (fun x => |(lift s n ω x i:ℝ)|)
    rw [peak,e]
    exact single_le_sum (f := fun y => f y ω) (fun _ _ => (exp_pos _).le) hx
  have a (x) (hx : x ∈ sites 3 n) : Integrable (f x) (law 3 s) := (leg_exp_abs hs n i hx).1
  have b := integrable_finsetSum (sites 3 n) a
  have c := b.mono' (peak_meas s n i).exp.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact h ω)
  refine ⟨c,(integral_mono c b h).trans ?_⟩
  rw [integral_finsetSum _ a]
  refine (sum_le_sum (fun x hx => (leg_exp_abs hs n i hx).2)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,size_eq]
  rfl

theorem peak_moment {s : ℝ} (hs : 0 < s) (n : ℕ) (i : Fin 3) (k : ℕ) :
    Integrable (fun ω => peak s n i ω ^ k) (law 3 s) ∧
    (∫ ω, peak s n i ω ^ k ∂law 3 s) ≤ k.factorial * (V n * expBound s) := by
  have a := (peak_exp hs n i).1.const_mul (k.factorial:ℝ)
  have h (ω) : peak s n i ω ^ k ≤ k.factorial * exp (peak s n i ω) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
      (pow_div_factorial_le_exp _ (peak_nonneg ..) _)
  have b := a.mono' ((peak_meas s n i).pow_const k).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (peak_nonneg ..) _)]; exact h ω)
  refine ⟨b,(integral_mono b a h).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (peak_exp hs n i).2 (Nat.cast_nonneg _)

theorem loop_sub {s : ℝ} {n : ℕ} {ω : Ω} {C : Finset Loc} (hc : C ∈ loops s n ω) :
    C ⊆ sites 3 n := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  exact filter_subset ..

theorem D_bound {s : ℝ} {n : ℕ} {ω : Ω} {C : Finset Loc} (hc : C ∈ loops s n ω)
    (i : Fin 3) : |(D s n ω C i:ℝ)| ≤ C.card * peak s n i ω := by
  rw [D,Finset.sum_apply i C (lift s n ω),Int.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa using sum_le_sum (s := C) (fun x hx => le_peak s n i ω (loop_sub hc hx))

theorem S_bound {s : ℝ} {n : ℕ} {ω : Ω} {x : Loc} (hx : x ∈ sites 3 n)
    (k : ℕ) (i : Fin 3) : |(S s n ω x k i:ℝ)| ≤ k * peak s n i ω := by
  rw [S,Finset.sum_apply i (range k) (fun j => lift s n ω ((box s n ω)^[j] x)),Int.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa using sum_le_sum (s := range k)
    (fun j _ => le_peak s n i ω (iterate_mem (box_mem s n ω) hx j))

theorem D_min {s : ℝ} {n : ℕ} {ω : Ω} {C : Finset Loc} (hc : C ∈ loops s n ω)
    {i : Fin 3} (h : D s n ω C i ≠ 0) :
    (side n:ℝ) ≤ |(D s n ω C i:ℝ)| := by
  have u : (side n:ℤ) ∣ D s n ω C i := ⟨W s n ω C i,(winding s n ω hc i).symm⟩
  have l := Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr u)
  exact_mod_cast l

theorem short_zero {s : ℝ} {n t : ℕ} {ω : Ω} (h : (t:ℝ)*peak s n 0 ω < side n) :
    shortEnergy s n t ω = 0 := by
  refine sum_eq_zero fun C hc => ?_
  obtain ⟨hc,hct⟩ := mem_filter.mp hc
  have e : D s n ω C 0 = 0 := by
    by_contra ne
    exact (not_le.mpr h) ((D_min hc ne).trans ((D_bound hc 0).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hct) (peak_nonneg ..))))
  simp [energy,e]

end PD3
