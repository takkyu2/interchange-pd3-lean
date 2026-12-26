module

public import PD3.PortUniform

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Real Abel
variable {v : ℕ → ℝ} {s r₀ K : ℝ} {n : ℕ}

theorem rate_bracket (hn : 0 < n) :
    Abel.rate n ≤ Abel.mesh (2*n) ∧ (1-Abel.rate n)*(2*(n:ℝ)) ≤ 2 := by
  have t := Abel.rate_lower hn
  have e : -(1/(n:ℝ))+1 ≤ Abel.rate n := add_one_le_exp _
  have w : (0:ℝ) < n := by positivity
  unfold Abel.mesh
  push_cast
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  have b := mul_le_mul_of_nonneg_right e w.le
  rw [add_mul,neg_mul,div_mul_cancel₀ _ w.ne'] at b
  constructor <;> linarith

theorem bounded_linear (h : regular v) (h0 : v 0 = 0) (hp : ∀ i, 0 ≤ v i)
    (a : 0 < A) (b : ∀ᶠ i in atTop, geometric v i ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ i : ℕ, v i ≤ K*i := by
  obtain ⟨N,u⟩ := eventually_atTop.mp b
  refine ⟨N*v 1 + 64*A/exp (-1),add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg _) (hp 1)) (by positivity),fun n => ?_⟩
  rw [add_mul]
  rcases le_or_gt n N with t|t
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact (ballistic h h0 hp n).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hp 1))])
  have hn : 0 < n := by omega
  have w : 1 < 2*n := by omega
  have r := Abel.rate_mem hn
  have q := mesh_mem w
  obtain ⟨e,f⟩ := rate_bracket hn
  have k : abel v (Abel.mesh (2*n)) ≤ A := by
    rw [shift_geometric h h0 hp w]
    exact (mul_le_mul_of_nonneg_right (u _ (by omega : N ≤ 2*n)) q.1.le).trans
      (mul_le_of_le_one_right a.le q.2.le)
  have z : abel v (Abel.rate n) ≤ 4*A := by
    refine le_trans (b := ((1-Abel.rate n)*((2*n:ℕ):ℝ))^2 * abel v (Abel.mesh (2*n))) ?_ ?_
    · rw [mesh_scale v (by omega)]
      exact mul_le_mul_of_nonneg_left ((Abel.series h h0 hp r).tsum_le_tsum (fun j =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.1.le e _) (hp j)) (Abel.series h h0 hp q))
        (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left k (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right ?_ a.le)
    push_cast
    exact (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr r.2.le) (by positivity)) f 2).trans (by norm_num)
  apply le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp 1))
    (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
  exact (from_series h h0 hp hn).trans (mul_le_mul_of_nonneg_right
    (by linarith only [z]) (Nat.cast_nonneg _))


theorem divide_period (h : regular v) (hp : ∀ i, 0 ≤ v i) (k : 0 < K)
    (b : ∀ i : ℕ, v i ≤ K*i) (w : 0 < n) (j : ℕ) :
    v j ≤ 2*K*n + 2*v n/(n:ℝ)^2 * (j:ℝ)^2 := by
  have r (i t : ℕ) : √(v (i+t*n)) ≤ √(v i)+t*√(v n) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul,← add_assoc,Nat.cast_succ]
      linarith only [ih,(abs_le.mp (h (i+t*n) n)).2]
  have x := r (j%n) (j/n)
  rw [Nat.mul_comm (j/n),Nat.mod_add_div] at x
  have y := pow_le_pow_left₀ (sqrt_nonneg _) x 2
  rw [sq_sqrt (hp _)] at y
  have z : √(v (j%n))^2 ≤ K*n := by
    rw [sq_sqrt (hp _)]
    exact (b _).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mod_lt _ w).le) k.le)
  have t : ((j/n:ℕ)*√(v n))^2 ≤ v n/(n:ℝ)^2 * (j:ℝ)^2 := by
    rw [mul_pow,sq_sqrt (hp _),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have i : ((j/n:ℕ):ℝ)*n ≤ j := by exact_mod_cast Nat.div_mul_le_self j n
    have f := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) i 2) (hp n)
    nlinarith only [f]
  rw [mul_div_assoc (2:ℝ)]
  nlinarith only [y,z,t,sq_nonneg (√(v (j%n))-(j/n:ℕ)*√(v n))]

theorem parabola (h : regular v) (h0 : v 0 = 0) (hp : ∀ i, 0 ≤ v i)
    (a : 0 ≤ A) (b : ∀ i : ℕ, v i ≤ K + A*i^2) (e : r₀ ∈ Set.Ioo 0 1) :
    abel v r₀ ≤ K*(1-r₀) + 2*A/(1-r₀) := by
  have g := hasSum_geometric_of_lt_one e.1.le e.2
  have p := hasSum_sq_mul_geometric_of_norm_lt_one
    (show ‖r₀‖ < 1 by rw [norm_eq_abs,abs_of_pos e.1]; exact e.2)
  have w := (g.mul_left K).add (p.mul_left A)
  have d : 0 < 1-r₀ := by linarith [e.2]
  refine le_trans (mul_le_mul_of_nonneg_left ((Abel.series h h0 hp e).tsum_le_tsum
    (fun i => (mul_le_mul_of_nonneg_right (b i) (pow_nonneg e.1.le _)).trans_eq
      (by simp only [add_mul,mul_assoc])) w.summable) (sq_nonneg _)) ?_
  rw [w.tsum_eq]
  have y : r₀ * (1+r₀) ≤ 2 := by nlinarith [e.1,e.2]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left y a]


end Conduct
end Gap

end PD3
