module

public import PD3.Changes
public import PD3.Mass

/-!
A nonasymptotic cutoff variance for the exact Poisson model. The two
evolving sites of a transposition move in the *same* permutation.
-/

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Slots

set_option synthInstance.maxSize 512

theorem mesh_size (s : ℝ) (n j : ℕ) :
    (Fintype.card (Indices 3 n s j):ℝ) = slots s j * (V n * 3) := by
  simp only [Indices,Inputs,Gate,Fintype.card_prod,Fintype.card_coe,
    card_range,Fintype.card_fin,(sizes 3 n).2,slots,V,volumeN,side,Nat.cast_mul,Nat.cast_pow]
  ring

theorem activation_total {s : ℝ} (hs : 0 < s) (n j : ℕ) (c : ℝ) :
    (∑ i : Indices 3 n s j, (prior s (bonds 3 n) (bin j) i).mass true * c^2) ≤
      3 * V n * s * c^2 := by
  simp only [equal_rate hs,sum_const,card_univ,nsmul_eq_mul,mesh_size]
  have a : chance s j ≤ s / slots s j := by
    unfold chance
    linarith [Real.add_one_le_exp (-stepSize s j),show stepSize s j = s / slots s j from rfl]
  have p : 0 < (slots s j : ℝ) := Nat.cast_pos.mpr (slots_pos s j)
  have v := V_pos n
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a (sq_nonneg c))
    (by positivity : 0 ≤ (slots s j:ℝ) * (V n * 3))).trans_eq ?_
  field_simp

theorem cutoff_variance {s : ℝ} (hs : 0 < s) (n t : ℕ) :
    (∫ ω, fraction s n t ω ^ 2 ∂law 3 s) -
      (∫ ω, fraction s n t ω ∂law 3 s)^2 ≤ 12*s*t^2 / V n := by
  have l := mesh_fraction s n t id (C := 1) (fun r hr => by
    simpa only [id,abs_of_nonneg hr.1] using hr.2)
  have l2 := mesh_fraction s n t (fun x => x^2) (C := 1) (fun r hr => by
    rw [abs_of_nonneg (sq_nonneg r)]
    exact pow_le_one₀ hr.1 hr.2)
  apply le_of_tendsto (l2.sub (l.pow 2))
  refine Eventually.of_forall fun j => ?_
  let S := clockSchedule 3 n s j (by decide)
  let p := prior s (bonds 3 n) (bin j)
  refine ((schedule_change S p t).product p).trans ?_
  apply (activation_total hs n j _).trans_eq
  rw [vol_eq]
  have v := V_pos n
  field_simp
  ring

theorem square_integrable (s : ℝ) (n t : ℕ) :
    Integrable (fun ω => fraction s n t ω ^ 2) (law 3 s) := by
  apply (integrable_const (μ := law 3 s) (1:ℝ)).mono'
    ((fraction_integrable s n t).aestronglyMeasurable.pow 2)
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (short_mem ..).1 (short_mem ..).2

theorem long_square (s : ℝ) (n t : ℕ) :
    Integrable (fun ω : Ω => longFraction n (box s n ω) t ^ 2) (law 3 s) ∧
    (∫ ω : Ω, longFraction n (box s n ω) t ^ 2 ∂law 3 s) =
      1 - 2*(∫ ω, fraction s n t ω ∂law 3 s) + (∫ ω, fraction s n t ω ^ 2 ∂law 3 s) := by
  have i := (integrable_const (μ := law 3 s) (1:ℝ)).sub
    ((fraction_integrable s n t).const_mul 2)
  have j := square_integrable s n t
  have e : (fun ω : Ω => longFraction n (box s n ω) t ^ 2) =
      fun ω => 1 - 2*fraction s n t ω + fraction s n t ω ^ 2 := by
    funext ω
    rw [long_compl]; ring
  rw [e]
  refine ⟨i.add j,?_⟩
  have i' : Integrable (fun ω => 1 - 2*fraction s n t ω) (law 3 s) := i
  rw [integral_add i' j,integral_sub (integrable_const _) ((fraction_integrable s n t).const_mul 2),
    integral_const_mul, integral_const]
  simp

theorem long_variance {s : ℝ} (hs : 0 < s) (n t : ℕ) :
    (∫ ω : Ω, longFraction n (box s n ω) t ^ 2 ∂law 3 s) ≤
      torusTail 3 s t n ^ 2 + 12*s*t^2 / V n := by
  rw [(long_square s n t).2,mean_fraction]
  have b := cutoff_variance hs n t
  rw [mean_fraction] at b
  linarith only [b]

end PD3
