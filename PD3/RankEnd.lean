module

public import PD3.Energy
public import PD3.Roots
public import PD3.RankMass

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

def terminal (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) : R3 :=
  fun d => (D s n ω (cycleAt s n ω i) d:ℝ) / Real.sqrt (V n)

theorem terminal_meas (s : ℝ) (n i : ℕ) :
    Measurable (fun ω => terminal s n ω i) :=
  measurable_obs s n fun cs _ l d =>
    (((∑ x ∈ entry cs i, l x) d:ℤ):ℝ) / Real.sqrt (V n)

theorem terminal_zero (s : ℝ) (n : ℕ) (ω : Ω) :
    ∑ i ∈ range (loops s n ω).card, terminal s n ω i = 0 := by
  ext d
  rw [Finset.sum_apply d _ (terminal s n ω)]
  simp only [terminal,cycleAt,← sum_div,← Int.cast_sum]
  rw [rank_sum _ (fun C => D s n ω C d),← Finset.sum_apply d _ (D s n ω),total_D]
  simp

theorem terminal_sq (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) :
    terminal s n ω i 0 ^ 2 = energy s n ω (cycleAt s n ω i) := by
  rw [terminal,div_pow,Real.sq_sqrt (V_pos n).le]
  rfl

theorem Phi_rank (s : ℝ) (n : ℕ) (ω : Ω) :
    Phi s n ω = ∑ i ∈ range (loops s n ω).card, terminal s n ω i 0 ^ 2 := by
  simp_rw [terminal_sq,cycleAt]
  exact (rank_sum _ _).symm

theorem terminal_pad {s : ℝ} {n : ℕ} {ω : Ω} {i : ℕ} (h : (loops s n ω).card ≤ i) :
    terminal s n ω i = 0 := by
  ext d
  simp [terminal,cycleAt,entry_zero h,D]

def windTail (s : ℝ) (n K : ℕ) (ω : Ω) :=
  Phi s n ω - ∑ i ∈ range K, terminal s n ω i 0 ^ 2

theorem windTail_bounds (s : ℝ) (n K : ℕ) (ω : Ω) :
    windTail s n K ω ∈ Set.Icc 0 (Phi s n ω) := by
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)⟩
  rw [Phi_rank]
  rcases le_total K (loops s n ω).card with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => sq_nonneg _)
  exact le_of_eq (sum_subset (f := fun i => terminal s n ω i 0 ^ 2) (range_mono h)
    (fun i _ hi => by rw [terminal_pad (not_lt.mp (mt mem_range.mpr hi))]; simp)).symm

theorem windTail_moments {s : ℝ} (hs : 0 < s) (n K k : ℕ) :
    Integrable (fun ω => windTail s n K ω ^ k) (law 3 s) := by
  have m : Measurable (windTail s n K) :=
    (measurable_Phi s n).sub (Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_pi_apply 0).comp (terminal_meas s n i)).pow_const 2)
  refine (Phi_moments hs n k).mono' (m.pow_const k).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  obtain ⟨a,b⟩ := windTail_bounds s n K ω
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg a _)]
  exact pow_le_pow_left₀ a b _

theorem endpoints_law (s : ℝ) (n K : ℕ) (ψ : (Fin K → ℝ × R3) → ℝ) :
    testAt s n K (fun z => ψ (fun i => ((z i).1, (z i).2 1))) =
      ∫ ω, ψ (fun i => (share s n ω i.val,terminal s n ω i.val)) ∂law 3 s := by
  unfold testAt conditional
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [← (roots s n K ω).const (ψ (fun i => (share s n ω i.val,terminal s n ω i.val)))]
  apply Law.congr_on
  intro r hr
  refine congrArg ψ (funext fun i => Prod.ext rfl ?_)
  exact funext (observed_end hr i)

end PD3
