module

public import PD3.SpectrumSum

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {D : Probe I X} {l : List I} {h : I → Bool} {f : I → ℝ}
  {C : Chart 3 N G} {q : ℝ} {s : X → X}

def tests (D : Probe I X) (G : Ground X) (f : I → ℝ) (τ : ℕ) (i : Index X τ) :=
  D.test f (wave G τ i)

def size (D : Probe I X) (G : Ground X) (f : I → ℝ) (M : ℝ) (d τ : ℕ) :=
  total D.C₀.wiring D.P (coeff M d τ) (tests D G f τ) D.w

theorem conserved_tests (D : Probe I X) (G : Ground X) (f : I → ℝ) (τ : ℕ) (i : Index X τ) :
    Conserved D.C₀.wiring (tests D G f τ i) :=
  GateCharge.conserved _ 0 _

theorem size_pos (D : Probe I X) (G : Ground X) (f : I → ℝ) (p : 0 ≤ M) (d τ : ℕ) :
    0 ≤ size D G f M d τ :=
  total_pos _ _ _ _ (coeff_pos p d τ)

variable (v : D.Window G l h K low) (b : ∀ i, |f i| ≤ 1) (U : Finset (I × X))
include v b

theorem local_flow (C : Chart 3 N G) (x : X) (p : 0 < T) :
    |totalFlow D.C₀.wiring (D.test f (Tent.weight G T x)) U D.w| ≤ 27 * K * T := by
  have e (z : I × X) (k : (D.C.edge z.1).Touch z.2) :
      |Tent.weight G T x (D.C.edge z.1).x| ≤ ind (z.2 ∈ ball G x T) * (1/(T:ℝ)^2) := by
    by_cases s : z.2 ∈ ball G x T
    · have w := Tent.weight_bound (G := G) p x (D.C.edge z.1).x
      rw [ind_true s,one_mul,abs_of_nonneg w.1]
      exact w.2
    have w : T ≤ G.dist x (D.C.edge z.1).x := by
      rw [mem_ball] at s
      have := G.step x _ (v.edges z.1)
      rcases k with u | u <;> rw [u] at s <;> omega
    rw [ind_false s,zero_mul,Tent.weight_off w,abs_zero]
  have j : ((ball G x T).card : ℝ) ≤ (3*(T:ℝ))^3 := by
    exact_mod_cast (C.ball_card x _).trans (Nat.pow_le_pow_left (by omega : 2*T+1 ≤ 3*T) 3)
  unfold totalFlow
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => abs_nonneg _)).trans ((v.measured_rows b _ _ _ (by positivity) e).trans ?_))
  refine (mul_le_mul_of_nonneg_right ((v.slit_card _).trans
    (mul_le_mul_of_nonneg_right j v.bound)) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem local_band (C : Chart 3 N G) (p : 0 < T) (a : T ≤ d) :
    (∑ x, totalFlow D.C₀.wiring (D.test f (Tent.weight G T x)) U D.w ^ 2) ≤
      (27*K*d)^2 * vol X := by
  have w (x : X) (_ : x ∈ univ) :
      totalFlow D.C₀.wiring (D.test f (Tent.weight G T x)) U D.w ^ 2 ≤ (27*K*d)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((local_flow v b U C x p).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) (mul_nonneg (by norm_num) v.bound))) _
  refine (sum_le_sum w).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,vol,mul_comm]

end Spectrum
end Gap

end PD3
