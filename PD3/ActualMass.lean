module

public import PD3.LostMass

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


variable {C : Chart 3 N G} {q : ℝ} {s : X → X} {f : I → ℝ}
  {T t τ d : ℕ} {good : (I → Bool) → Prop}

namespace Window
variable {D} (v : D.Window G l h K low) (b : ∀ i, |f i| ≤ 1)
include v b

theorem measured_rows (F : Finset X) (g : X → ℝ) (M : ℝ) (m : 0 ≤ M)
    (u : ∀ z : I × X, (D.C.edge z.1).Touch z.2 →
      |g (D.C.edge z.1).x| ≤ ind (z.2 ∈ F) * M) :
    ∑ z, |row D.C₀.wiring (D.test f g) D.w z| ≤ (D.slit h F).card * M := by
  have p (z : I × X) :
      |row D.C₀.wiring (D.test f g) D.w z| ≤ ind (z ∈ D.slit h F) * M := by
    rw [row,D.test_row,abs_mul]
    by_cases e : row D.C₀.wiring (GateCharge.spatial D.C₀ f) D.w z = 0
    · unfold row at e
      rw [e,abs_zero,zero_mul]
      exact mul_nonneg (ind_mem _).1 m
    have a := v.actual_port z e
    refine (mul_le_of_le_one_left (abs_nonneg _) ((D.spatial_bound f z _).trans (b _))).trans ?_
    rw [D.in_slit,and_iff_left a]
    exact u z a.1
  refine (sum_le_sum (fun z _ => p z)).trans_eq ?_
  rw [← sum_mul,Flags.sum_mark]
  simp

theorem mass_cap (g : X → ℝ) (u : ∀ x, |g x| ≤ 1) :
    ∑ z, |row D.C₀.wiring (D.test f g) D.w z| ≤ K * vol X := by
  refine (v.measured_rows b univ g 1 zero_le_one (fun z _ => ?_)).trans ?_
  · simpa using u (D.C.edge z.1).x
  rw [mul_one]
  exact v.slit_volume

theorem dropped_cap (g : X → ℝ) (u : ∀ x, |g x| ≤ 1) (good : (I → Bool) → Prop) :
    dropped D.C₀.wiring D.p D.P good (D.test f g) D.w ≤ 6 * (K * vol X)^2 := by
  refine (dropped_mass ..).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (v.mass_cap b g u) _) (by norm_num))

theorem small_signed (C : Chart 3 N G) (x : X) (p : 0 < T) :
    |D.signed f (Tent.weight G T x)| ≤ 27 * K * T := by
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
  unfold signed deadFlow totalFlow
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => abs_nonneg _)).trans ((v.measured_rows b _ _ _ (by positivity) e).trans ?_))
  refine (mul_le_mul_of_nonneg_right ((v.slit_card _).trans
    (mul_le_mul_of_nonneg_right j v.bound)) (by positivity)).trans_eq ?_
  field_simp
  ring

end Window
end Probe
end Gap

end PD3
