module

public import PD3.CoupledPath
public import PD3.PositiveSum

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real

/-- At every nonzero attained distance, an escape at a comparable side must have occurred. -/
theorem lattice_witness (s : ℝ) (k : ℕ) (ω : Ω)
    (h : radius ((lattice s ω)^[k] 0) ≠ 0) :
    ∃ m, radius ((lattice s ω)^[k] 0) ≤ travel s m k ω ∧ side m ≤ 4*travel s m k ω := by
  let m := 2 * radius ((lattice s ω)^[k] 0) - 1
  have a : m < 2 * travel s m k ω := by
    by_contra! hn
    have e := radius_S s m k ω
    rw [(confined hn).2] at e
    unfold m at *
    omega
  refine ⟨m,?_⟩
  unfold side
  unfold m at *
  omega

theorem finite_witness (s : ℝ) (n k : ℕ) (ω : Ω)
    (h : radius (S s n ω 0 k) ≠ 0) :
    ∃ m, radius (S s n ω 0 k) ≤ travel s m k ω ∧ side m ≤ 4*travel s m k ω := by
  rcases le_or_gt (2 * travel s n k ω) n with a|a
  · rw [(confined a).2] at h ⊢
    exact lattice_witness s k ω h
  exact ⟨n,radius_S ..,by unfold side; omega⟩

def budget (s u : ℝ) (k n : ℕ) (ω : Ω) : ℝ :=
  32 / (side n:ℝ)^2 * exp ((u+1) * (travel s n k ω:ℝ))

theorem budget_pos (s u : ℝ) (k n : ℕ) (ω : Ω) : 0 ≤ budget s u k n ω := by
  unfold budget; positivity

theorem budget_sum {s : ℝ} (hs : 0 < s) (u : ℝ) {k : ℕ} (hk : 0 < k) :
    (∀ᵐ ω ∂law 3 s, Summable (fun n => budget s u k n ω)) ∧
    Integrable (fun ω => ∑' n, budget s u k n ω) (law 3 s) := by
  let a := (u+1)*(k:ℝ)
  have hi (n) := travel_mgf hs n hk a
  have e (v : ℝ) : a*v/k = (u+1)*v := by unfold a; field_simp
  simp_rw [e] at hi
  have i (n) : Integrable (budget s u k n) (law 3 s) :=
    (hi n).1.const_mul _
  have g : Summable fun n => ∫ ω, budget s u k n ω ∂law 3 s := by
    have b : Summable (fun n : ℕ => 1/(side n:ℝ)^2) :=
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
        (show Injective side from fun _ _ h => Nat.add_right_cancel h)
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (budget_pos _ _ _ n)) ?_
      ((b.mul_left 32).mul_right (exp (6*s*(exp a-1))))
    intro n
    rw [show 32 * (1/(side n:ℝ)^2) = 32/(side n:ℝ)^2 by ring]
    unfold budget
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hi n).2 (by positivity)
  have h := positive_sum i (budget_pos s u k) g
  exact ⟨h.1,h.2.1⟩

theorem exp_budget {s u : ℝ} (hu : 0 ≤ u) {k : ℕ} {ω : Ω}
    (ha : Summable (fun n => budget s u k n ω)) {r : ℕ}
    (he : r ≠ 0 → ∃ n, r ≤ travel s n k ω ∧ side n ≤ 4*travel s n k ω) :
    exp (u * (r:ℝ)) ≤ 1 + ∑' n, budget s u k n ω := by
  have b : 0 ≤ ∑' n, budget s u k n ω := tsum_nonneg fun n => budget_pos ..
  by_cases hr : r = 0
  · simpa [hr] using b
  obtain ⟨n,hn,hd⟩ := he hr
  have x := (ha.le_tsum n (fun m _ => budget_pos ..))
  refine le_trans ?_ (le_add_of_nonneg_of_le zero_le_one x)
  let t : ℝ := travel s n k ω
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have d : (side n:ℝ)^2 ≤ 32 * exp t := by
    have w : (side n:ℝ) ≤ 4*t := by unfold t; exact_mod_cast hd
    have a := pow_le_pow_left₀ (Nat.cast_nonneg _) w 2
    have z := pow_div_factorial_le_exp t ht 2
    norm_num at z
    linarith
  refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hu)).trans ?_
  change exp (u*t) ≤ 32 / (side n:ℝ)^2 * exp ((u+1)*t)
  rw [add_mul,one_mul,exp_add,div_mul_eq_mul_div,le_div_iff₀ (pow_pos (side_pos n) _)]
  exact (mul_le_mul_of_nonneg_left d (exp_pos (u*t)).le).trans_eq (by ring)

theorem path_domination {s : ℝ} (hs : 0 < s) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∃ B : Ω → ℝ, Integrable B (law 3 s) ∧ ∀ᵐ ω ∂law 3 s,
      exp (u * (radius ((lattice s ω)^[k] 0):ℝ)) ≤ B ω ∧
      ∀ n, exp (u * (radius (S s n ω 0 k):ℝ)) ≤ B ω := by
  rcases eq_or_ne k 0 with rfl|h
  · exact ⟨fun _ => 1,integrable_const _,Eventually.of_forall fun _ => by simp [S]⟩
  obtain ⟨a,b⟩ := budget_sum hs u (Nat.pos_of_ne_zero h)
  refine ⟨fun ω => 1 + ∑' n, budget s u k n ω, (integrable_const _).add b,?_⟩
  filter_upwards [a] with ω hω
  exact ⟨exp_budget hu hω (lattice_witness s k ω),
    fun n => exp_budget hu hω (finite_witness s n k ω)⟩

end PD3
