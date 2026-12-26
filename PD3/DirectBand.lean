module

public import PD3.ActualMass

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

omit [DecidableEq X] [Fintype X] in
theorem tent_unit (G : Ground X) (p : 0 < T) (x y : X) :
    |Tent.weight G T x y| ≤ 1 := by
  have e := Tent.weight_bound (G := G) p x y
  have k : (1:ℝ) ≤ T := by exact_mod_cast Nat.succ_le_of_lt p
  rw [abs_of_nonneg e.1]
  exact e.2.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ k))

variable {D}

theorem Window.small_band (v : D.Window G l h K low) (C : Chart 3 N G)
    (b : ∀ i, |f i| ≤ 1) (p : 0 < T) (e : T ≤ d) :
    Tent.band G (D.current f) T ≤ (27*K*d)^2 * vol X := by
  unfold Tent.band
  simp only [D.current_eq]
  have w (x : X) (_ : x ∈ univ) : D.signed f (Tent.weight G T x) ^ 2 ≤ (27*K*d)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((v.small_signed b C x p).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) (mul_nonneg (by norm_num) v.bound))) _
  refine (sum_le_sum w).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,vol,mul_comm]

end Probe
end Gap

end PD3
