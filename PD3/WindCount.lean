module

public import PD3.SlabReturn

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


/-- Number of cycles with nonzero winding in the first direction. -/
def windCount (s : ℝ) (n : ℕ) (ω : Ω) :=
  ∑ C ∈ loops s n ω, ind (D s n ω C 0 ≠ 0)

theorem windCount_bounds (s : ℝ) (n : ℕ) (ω : Ω) :
    windCount s n ω ∈ Set.Icc 0 (V n) := by
  refine ⟨sum_nonneg fun _ _ => (ind_mem _).1,?_⟩
  rw [V,← loops_card s n ω,Nat.cast_sum]
  exact sum_le_sum fun C h =>
    (ind_mem _).2.trans (Nat.one_le_cast.mpr (card_pos.mpr (cycle_nonempty h)))

theorem windCount_int (s : ℝ) (n : ℕ) : Integrable (windCount s n) (law 3 s) := by
  have h : Measurable (windCount s n) := measurable_obs s n fun _ π g =>
    ∑ C ∈ cycles (sites 3 n) π, ind ((∑ x ∈ C, g x) 0 ≠ 0)
  refine (integrable_const (V n)).mono' h.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (windCount_bounds ..).1]
  exact (windCount_bounds ..).2

open Toth34.Grid
namespace Gap.Wind
open PD3.Dyadic MarkedCurrent Pin Pulse
variable {s : ℝ} {n t i M : ℕ} {ω : Ω} {x : Point 3 n}
def bands (σ : State n) (x : Point 3 n) :=
  ∑ i ∈ range (scales n + 1), jointExit x (2^(i+1)) σ / (2:ℝ)^i

def totalBands (σ : State n) := ∑ x, bands σ x

theorem bands_nn (σ : State n) (x : Point 3 n) : 0 ≤ bands σ x :=
  sum_nonneg fun _ _ => div_nonneg (ind_mem _).1 (by positivity)

theorem count_point (z : peak s n 0 ω ≤ rangeStep n) (x : Point 3 n) :
    ind (D s n ω (orbitIn (sites 3 n) (box s n ω) x.val) 0 ≠ 0) / (life s n x.val ω:ℝ) ≤
      bands (physical s n ω) x := by
  let m := life s n x.val ω
  let j := Nat.log 2 m
  have p : 0 < m := card_pos.mpr ⟨_,self_mem _ x.property⟩
  have b : m ≤ volumeN n := (card_le_card (filter_subset ..)).trans_eq (size_eq n)
  have h : j ∈ range (scales n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b.trans (Nat.le_succ _))))
  by_cases r : D s n ω (orbitIn (sites 3 n) (box s n ω) x.val) 0 ≠ 0
  case neg =>
    rw [ind_false r,zero_div]
    exact bands_nn ..
  refine le_trans ?_ (single_le_sum
    (f := fun i => jointExit x (2^(i+1)) (physical s n ω) / (2:ℝ)^i)
    (fun _ _ => div_nonneg (ind_mem _).1 (by positivity)) h)
  rw [ind_true r,joint_exit_true z (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le r]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 p.ne')

theorem count_price (z : peak s n 0 ω ≤ rangeStep n) :
    windCount s n ω ≤ totalBands (physical s n ω) := by
  refine le_trans ?_ (sum_le_sum (s := univ) fun x _ => count_point z x)
  rw [Finset.sum_coe_sort (sites 3 n) (fun x =>
    ind (D s n ω (orbitIn (sites 3 n) (box s n ω) x) 0 ≠ 0) / (life s n x ω:ℝ))]
  unfold life
  rw [by_cycle s n ω (fun C _ => ind (D s n ω C 0 ≠ 0) / (C.card:ℝ))]
  refine le_of_eq (sum_congr rfl fun C hc => ?_)
  have c : (0:ℝ) < C.card := Nat.cast_pos.mpr (card_pos.mpr (cycle_nonempty hc))
  rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ c.ne']

end Gap.Wind

end PD3
