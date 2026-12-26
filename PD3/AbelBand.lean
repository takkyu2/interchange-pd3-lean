module

public import PD3.AbelLocal

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Real
namespace Abel

def band (d : ℝ) := min (cut (3*d) - cut (4*d)) (cut 0 - cut d)

theorem band_pos {d : ℝ} (hd : 0 < d) : 0 < band d :=
  lt_min (sub_pos.mpr (cut_anti (by linarith))) (sub_pos.mpr (cut_anti hd))

variable {n : ℕ} {u : ℕ → ℝ} {C d ε : ℝ}

theorem core_set (hn : 0 < n) (h : 1 ≤ d*n) :
    ∃ A : Finset ℕ, d*n ≤ (A.card:ℝ) ∧ ∀ m ∈ A,
      cut (3*d) ≤ rate n^m ∧ rate n^m ≤ cut d := by
  let k := ⌊d*n⌋₊
  have a : (k:ℝ) ≤ d*n := Nat.floor_le (by linarith)
  have b : d*n < k+1 := Nat.lt_floor_add_one _
  refine ⟨(range (k+1)).image (fun i => n+(k+1+i)),?_,?_⟩
  · rw [card_image_of_injective _ (by intro i j e; simpa using e),card_range]
    push_cast
    exact b.le
  intro m hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  have c : (i:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  rw [cut_pow hn]
  have p : 0 < (n:ℝ) := by positivity
  constructor
  · apply cut_anti.antitone
    rw [div_le_iff₀ p]; push_cast; linarith
  · apply cut_anti.antitone
    rw [le_div_iff₀ p]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]

theorem bump_lower (hu : ∀ j, |u j| ≤ C * j)
    (hd : 0 < d) (hε : 0 < ε) (hn : 0 < n) (h : 1 ≤ d*n)
    (ha : ∀ j : ℕ, (j:ℝ) ≤ 4*d*n → ε*n ≤ u (n+j)) :
    d*ε*cut (3*d)*band d / 4 ≤ test u (bump d) (rate n) := by
  have hb := band_pos hd
  have hc : 0 < cut (3*d) := exp_pos _
  have hr := rate_mem hn
  let x := fun j => rate n ^ j
  let w := fun j => u j * x j * bump d (x j)
  have p (j : ℕ) (hj : 0 < bump d (x j)) : ε*n ≤ u j := by
    obtain ⟨k,rfl,a⟩ := bump_support hn hj
    exact ha k a
  have b (j) : 0 ≤ w j := by
    unfold w
    rcases (bump_nonneg d (x j)).eq_or_lt with e|e
    · rw [← e,mul_zero]
    exact mul_nonneg (mul_nonneg (le_trans (by positivity) (p j e))
      (pow_nonneg hr.1.le _)) e.le
  obtain ⟨A,hA,g⟩ := core_set hn h
  have c (m) (hm : m ∈ A) : ε*n*cut (3*d)*band d ≤ w m := by
    obtain ⟨hl,hr⟩ := g m hm
    have he : band d ≤ bump d (x m) :=
      le_trans (min_le_min (sub_le_sub_right hl _) (sub_le_sub_left hr _)) (le_max_right ..)
    exact mul_le_mul (mul_le_mul (p m (hb.trans_le he)) hl hc.le
      ((by positivity : 0 ≤ ε*n).trans (p m (hb.trans_le he)))) he hb.le
      (mul_nonneg ((by positivity : 0 ≤ ε*n).trans (p m (hb.trans_le he))) (hc.le.trans hl))
  have z : d*n*(ε*n*cut (3*d)*band d) ≤ ∑' j, w j := by
    refine (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ ε*n*cut (3*d)*band d)).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum c).trans ?_
    exact (summable_test hu hr (bump_cont d)).sum_le_tsum A fun j _ => b j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z (sq_nonneg (1-rate n)))
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 1/2) (rate_lower hn) 2)
    (by positivity : 0 ≤ d*ε*cut (3*d)*band d)
  linarith

end Abel

end PD3
