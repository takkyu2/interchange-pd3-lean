module

public import PD3.ResolDual

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers
namespace Gap
namespace Periodic
variable {L i j k d : ℤ}


def primitive (n x : ℝ) := x*(n-x)*(n-2*x)/((n-1)*(n-2))
def step (n x : ℝ) := 1 - 6*x*(n-1-x)/((n-1)*(n-2))

theorem difference {N : ℝ} (n : 3 ≤ N) (x : ℝ) :
    primitive N (x+1) - primitive N x = step N x := by
  have a : 0 < N-1 := by linarith
  have b : 0 < N-2 := by linarith
  unfold primitive step
  field_simp
  ring

theorem short_mod (e : i ≡ j [ZMOD L]) (k : |j| ≤ d) :
    |i| ≤ d ∨ L - |i| ≤ d := by
  by_cases b : i = j
  · exact Or.inl (b.symm ▸ k)
  have v := abs_le.mp k
  have w := abs_le.mp (show |i| ≤ |i| from le_rfl)
  rcases lt_or_gt_of_ne b with g|g
  · have := Int.le_of_dvd (by omega : 0 < j-i) (Int.modEq_iff_dvd.mp e)
    omega
  have := Int.le_of_dvd (by omega : 0 < i-j) (Int.modEq_iff_dvd.mp e.symm)
  omega

theorem parabola (a : 0 ≤ i) (b : i < L) (c : 0 ≤ j) (f : j < L)
    (e : i - j ≡ k [ZMOD L]) (m : |k| ≤ d) :
    |i*(L-1-i) - j*(L-1-j)| ≤ L*d := by
  rw [show i*(L-1-i) - j*(L-1-j) = (i-j)*(L-1-i-j) by ring,abs_mul]
  have u : |i-j| ≤ L := by rw [abs_le]; omega
  have v : |L-1-i-j| ≤ L - |i-j| := by
    rw [abs_le]; cases le_total i j with
    | inl g => rw [abs_of_nonpos (by omega : i-j ≤ 0)]; omega
    | inr g => rw [abs_of_nonneg (by omega : 0 ≤ i-j)]; omega
  rcases short_mod e m with g|g
  · rw [mul_comm]
    exact mul_le_mul (v.trans (sub_le_self _ (abs_nonneg _))) g (abs_nonneg _) (by omega)
  exact mul_le_mul u (v.trans g) (abs_nonneg _) (by omega)


theorem step_lip (n : 3 ≤ L) (a : 0 ≤ i) (b : i < L) (c : 0 ≤ j) (f : j < L)
    (e : i - j ≡ k [ZMOD L]) (m : |k| ≤ d) :
    (L:ℝ) * |step L i - step L j| ≤ 36 * (d:ℝ) := by
  have l : (3:ℝ) ≤ L := by exact_mod_cast n
  have w : 0 ≤ (d:ℝ) := by exact_mod_cast (abs_nonneg _).trans m
  have s : 0 < (L:ℝ) := by linarith
  have g : 0 < ((L:ℝ)-1)*(L-2) := mul_pos (by linarith) (by linarith)
  have h : (L:ℝ)^2 ≤ 6 * ((L-1)*(L-2)) := by
    linarith only [l,sq_nonneg ((L:ℝ)-3)]
  have u : |(i:ℝ)*(L-1-i) - j*(L-1-j)| ≤ (L:ℝ)*d :=
    by exact_mod_cast parabola a b c f e m
  rw [show step L i - step L j =
      -6 * ((i:ℝ)*(L-1-i) - j*(L-1-j)) / ((L-1:ℝ)*(L-2)) by unfold step; ring]
  rw [abs_div,abs_mul,abs_of_pos g,← mul_div_assoc,div_le_iff₀ g]
  norm_num
  linarith only [mul_le_mul_of_nonneg_left u s.le,mul_le_mul_of_nonneg_right h w]

theorem residue_eq (a : 0 ≤ i) (b : i < L) (c : 0 ≤ j) (f : j < L)
    (e : j ≡ i [ZMOD L]) : j = i := by
  change j % L = i % L at e
  rwa [Int.emod_eq_of_lt c f,Int.emod_eq_of_lt a b] at e

theorem step_wrap (n : 3 ≤ L) (a : 0 ≤ i) (b : i < L) (c : 0 ≤ j) (f : j < L)
    (e : j ≡ i+1 [ZMOD L]) :
    primitive L j - primitive L i = step L i := by
  rw [← difference (by exact_mod_cast n : (3:ℝ) ≤ L),sub_left_inj]
  rcases lt_or_eq_of_le (by omega : i+1 ≤ L) with t|t
  · rw [residue_eq (by omega) t c f e]
    push_cast
    rfl
  change j % L = (i+1) % L at e
  rw [Int.emod_eq_of_lt c f,t,Int.emod_self] at e
  rw [show (i:ℝ)+1 = L by exact_mod_cast t,e]
  simp [primitive]

end Periodic
end Gap

end PD3
