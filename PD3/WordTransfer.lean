module

public import PD3.GridGround
public import PD3.SpatialLaw
public import PD3.Peak

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace MeshLift
open Slots
set_option synthInstance.maxSize 512
variable {s : ℝ} {n : ℕ}

open Real

/-- The cost of every polynomial in the entire clock history can be
paid before discretizing that history. -/
theorem length_exp (hs : 0 < s) (n : ℕ) :
    Integrable (fun ω => exp (history s n ω).length) (law 3 s) ∧
    (∫ ω, exp (history s n ω).length ∂law 3 s) =
      exp (s * ((bonds 3 n).card * (exp 1 - 1))) := by
  refine word_series hs n (fun w => exp w.length) (fun _ => (exp_pos _).le) _ ?_
  intro k
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [sum_words,pow_succ]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,exp_add,← sum_mul,ih,sum_const,
      nsmul_eq_mul]
    ring

theorem length_moment (hs : 0 < s) (n k : ℕ) :
    Integrable (fun ω => ((history s n ω).length:ℝ)^k) (law 3 s) := by
  refine ((length_exp hs n).1.mul_const (k.factorial:ℝ)).mono'
    (history_measurable s n (fun w => (w.length:ℝ)^k)).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
    (pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _)

theorem record_eq (s : ℝ) (n : ℕ) (ω : Ω) :
    concatenate s (record s (bonds 3 n) ω) = history s n ω := by
  rw [history,Period.ordered,← layers_order s,List.flatMap_map]
  rfl

theorem count_le (s : ℝ) (n m : ℕ) (ω : Ω) :
    (concatenate s (approx s (bonds 3 n) m (input s (bonds 3 n) (bin m) ω))).length ≤
    (history s n ω).length := by
  rw [← record_eq]
  unfold concatenate
  induction layers s with
  | nil => simp
  | cons i t ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append]
    apply Nat.add_le_add _ ih
    rw [approx,meshSet_eq,List.length_map,Finset.length_sort,record,List.length_map]
    simpa only [List.length_map] using List.toFinset_card_le ((word (bonds 3 n) (ω i)).map (stamp (ω i) m))

/-- Fixed physical volume, arbitrary polynomially bounded functional
of the entire ordered word, including its seam crossings. -/
theorem trial_word (hs : 0 < s) {k : ℕ} {C : ℝ} (a : 0 ≤ C)
    (Y : List Bond3 → ℝ) (b : ∀ w, |Y w| ≤ C * (w.length:ℝ)^k) :
    Integrable (fun ω => Y (history s n ω)) (law 3 s) ∧
    Tendsto (fun m => trial s (bonds 3 n) m (fun r => Y (concatenate s r)))
      atTop (𝓝 (∫ ω, Y (history s n ω) ∂law 3 s)) := by
  have h := (length_moment hs n k).const_mul C
  refine ⟨h.mono' (history_measurable s n Y).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact b _),?_⟩
  simp_rw [← record_eq s n]
  refine trial_limit s (bonds 3 n) (fun r => Y (concatenate s r)) h ?_
  intro m
  exact ae_of_all _ fun ω => (b _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (count_le s n m ω)) k) a)

end MeshLift


end PD3
