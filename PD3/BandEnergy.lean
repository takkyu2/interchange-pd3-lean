module

public import PD3.BandMoments

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Real
variable {b : ℝ}

theorem mismatch_mem {X : Type} [DecidableEq X] (U W : Finset X) (x : X) :
    mismatch U W x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨abs_nonneg _,abs_le.mpr (by
    have a := ind_mem (x ∈ U)
    have b := ind_mem (x ∈ W)
    exact ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩)⟩

def mismatchCount {X : Type} [DecidableEq X] [Fintype X] (U W : Finset X) :=
  ∑ x, mismatch U W x

theorem square_diff (p : 0 < b) (s : ℝ) (ω : Ω) (U W : Finset (Point 3 n)) :
    (∑ y, (selected d s n ω U y - selected d s n ω W y)^2) ≤
    b^2*mismatchCount U W + (∑ x : Point 3 n, cubics s d x ω)/b := by
  have r := mul_le_mul_of_nonneg_left (selected_sum d s ω U W) p.le
  have t (x : Point 3 n) := move_cut p (mismatch_mem U W x).1 (mismatch_mem U W x).2
    (Nat.cast_nonneg (α := ℝ) (moves n (history s n ω) x.val))
  have u := sum_le_sum (s := univ) fun x _ => t x
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_div] at u
  have v := sum_le_sum (s := univ) (fun y _ => score_cut p (selected_le d s ω U W y))
  rw [sum_add_distrib,← mul_sum,← sum_div] at v
  apply v.trans
  apply le_trans (add_le_add (r.trans u) le_rfl)
  unfold cubics mismatchCount
  rw [sum_add_distrib,add_assoc,← add_div,add_comm (∑ x : Point 3 n, (moves n (history s n ω) x.val:ℝ)^3)]

theorem state_integral (s : ℝ) (F : State n → ℝ) :
    Integrable (fun ω => F (physical s n ω)) (law 3 s) := by
  have h := integrable_finsetSum (μ := law 3 s) univ
    (fun σ _ => (state_int s n σ).mul_const (F σ))
  simpa [ind] using h

theorem total_cubic (hs : 0 < s) (n : ℕ) :
    Integrable (fun ω => ∑ x : Point 3 n, cubics s d x ω) (law 3 s) ∧
    (∫ ω, ∑ x : Point 3 n, cubics s d x ω ∂law 3 s) ≤ V n * cubicCost s := by
  have h := fun (x : Point 3 n) (_ : x ∈ univ) => (cubic_bound d hs x).1
  refine ⟨integrable_finsetSum _ h,?_⟩
  rw [integral_finsetSum _ h]
  apply (sum_le_card_nsmul _ _ (cubicCost s) (fun x _ => (cubic_bound d hs x).2)).trans_eq
  rw [card_univ,nsmul_eq_mul]
  exact congrArg (· * cubicCost s) (vol_eq n)


variable (s : ℝ) (U W : State n → Finset (Point 3 n))

def difference (ω : Ω) (y : Point 3 n) :=
  selected d s n ω (U (physical s n ω)) y - selected d s n ω (W (physical s n ω)) y

def mismatchCost (b : ℝ) (ω : Ω) :=
  b^2 * mismatchCount (U (physical s n ω)) (W (physical s n ω)) +
    (∑ x : Point 3 n, cubics s d x ω)/b

theorem mismatch_price (hs : 0 < s) (v : 0 ≤ b) :
    Integrable (mismatchCost d s U W b) (law 3 s) ∧
    (∫ ω, mismatchCost d s U W b ω ∂law 3 s) ≤
      b^2*(spatialLaw s n).E (fun σ => mismatchCount (U σ) (W σ)) + V n*cubicCost s / b := by
    have c := (state_integral s (fun σ => mismatchCount (U σ) (W σ))).const_mul (b^2)
    have h := total_cubic d hs n
    refine ⟨c.add (h.1.div_const _),?_⟩
    unfold mismatchCost
    rw [integral_add c (h.1.div_const _),integral_const_mul,integral_div,spatial_E]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right h.2 v)

theorem difference_int (hs : 0 < s) (y : Point 3 n) :
    Integrable (fun ω => difference d s U W ω y ^ 2) (law 3 s) := by
  have e : Measurable (fun ω => difference d s U W ω y ^ 2) := by
    simp only [difference,selected,physical,box_word]
    exact history_measurable s n fun w =>
      let σ := restrictBox n (Period.transact (endpoint n) w)
      ((∑ x ∈ U σ, visits n d y.val w x.val) - ∑ x ∈ W σ, visits n d y.val w x.val)^2
  refine ((clock_mom d hs y 2).1.const_mul 16).mono' e.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  have k := pow_le_pow_left₀ (abs_nonneg _) (selected_le d s ω (U (physical s n ω))
    (W (physical s n ω)) y) 2
  rw [mul_pow] at k
  exact k.trans_eq (by norm_num)



def squared (ω : Ω) := ∑ y, difference d s U W ω y^2

theorem squared_integrable (hs : 0 < s) : Integrable (squared d s U W) (law 3 s) :=
  integrable_finsetSum _ fun y _ => difference_int d s U W hs y

theorem squared_bound (hs : 0 < s) (v : 0 < b) :
    (∫ ω, squared d s U W ω ∂law 3 s) ≤
      b^2*(spatialLaw s n).E (fun σ => mismatchCount (U σ) (W σ)) + V n*cubicCost s / b := by
  obtain ⟨h,i⟩ := mismatch_price d s U W hs v.le
  exact (integral_mono (squared_integrable d s U W hs) h
    (fun ω => square_diff d v s ω (U (physical s n ω)) (W (physical s n ω)))).trans i


end CurrentBand
end Gap

end PD3
