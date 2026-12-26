module

public import PD3.ResolOverlap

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


open Current.Resol

abbrev res (h : I → Bool) (β : ℝ) := kernel D.bare D.p D.cut (D.events h) β

variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  {t k : ℕ} {β M : ℝ} {x y : I × X}

def crossPrice (K M : ℝ) := (1+K)*(125*M^2)+M


variable (u : Moving.Top N t) (p : fixedPin D C B J R q l)
  (d : rate N ≤ β)
include a v u p

include d in
theorem res_decay (x y : I × X) :
    ((G.dist x.2 y.2:ℝ)+1)*D.res h β x y ≤ greenCost B j R r t K low :=
  (mul_le_mul_of_nonneg_left
    (kernel_le (D.bare_grounded v.active) (rate_nonneg N) d D.base_subset x y)
    (by positivity)).trans (a.decay v u p x y)

include d in
theorem res_small (x y : I × X) : D.res h β x y ≤ greenCost B j R r t K low :=
  (le_mul_of_one_le_left (nonneg (D.bare_grounded v.active) ((rate_nonneg N).trans d) _ _ _)
    (by simp : 1 ≤ (G.dist x.2 y.2:ℝ)+1)).trans (a.res_decay v u p d x y)

include d in
theorem res_log (x : I × X) :
    grad (1 / (N:ℝ)) (D.res h β x x) ≤ greenCost B j R r t K low + Real.log N := by
  have e : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt u.1
  have b : 0 ≤ D.res h β x x :=
    nonneg (D.bare_grounded v.active) ((rate_nonneg N).trans d) _ _ _
  have l : 1 / (N:ℝ) ≤ 1 := (div_le_iff₀ e).mpr (by
    rw [one_mul]
    exact_mod_cast (show 1 ≤ N by have := u.1; omega))
  rw [grad,one_div,Real.log_inv]
  rw [one_div] at l
  linarith only [Real.log_le_sub_one_of_pos (show 0 < D.res h β x x + (N:ℝ)⁻¹ by positivity),
    l, a.res_small v u p d x x]

include d in
theorem overlap (x y : I × X) (j₀ : β*((2:ℝ)^k)^2 ≤ 1) :
    β * ∑ z ∈ D.events h, D.res h β z x * D.res h β y z ≤
      crossPrice K (greenCost B j R r t K low) / 2^k := by
  have n := a.green_nonneg v u p
  have b := (rate_nonneg N).trans d
  have g := D.bare_grounded v.active
  have i := short_square v C n
    (fun z => nonneg g b (D.events h) z x) (fun z => a.res_decay v u p d z x)
    b j₀ (col_mass g b _ x)
  have f := short_square (y := y) v C n
    (fun z => nonneg g b (D.events h) y z) (fun z => by rw [C.symm]; exact a.res_decay v u p d y z)
    b j₀ (row_mass g b _ y)
  have e := sum_nonneg (s := D.events h) fun z _ =>
    sq_nonneg (D.res h β z x - D.res h β y z)
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum] at e
  rw [le_div_iff₀' (by positivity : (0:ℝ) < 2^k)]
  unfold crossPrice res at *
  linarith only [i,f,mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2^k by positivity) b) e]

omit a v u p in
def late (B j R r t : ℕ) (K low : ℝ) := (1+K)^2 * delayCost B j R r t K low

theorem res_trace (g : I × X → I × X → ℝ) :
    (traceFlow D.bare D.p D.cut g - traceWith D.bare D.p g (D.res h (rate N)))^2 ≤
      energy D.bare D.p D.cut g * late B j R r t K low := by
  have y := D.bare_grounded v.active
  have n := a.green_nonneg v u p
  have w := (losses B j R r t v.bound v.positive).2.2
  have l := v.bound
  have e : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt u.1
  have i (x) := all_square v C n
    (fun z => nonneg y (rate_nonneg N) (D.events h) z x)
    (fun z => a.res_decay v u p le_rfl z x) u
  have f := sum_le_card_nsmul (D.events h) (fun z => entry D.bare D.p D.cut z z)
    _ (fun z _ => a.inverse_bound v p u z z)
  rw [nsmul_eq_mul] at f
  have q₁ := f.trans (mul_le_mul_of_nonneg_right v.event_volume (by positivity))
  rw [C.vol_eq] at q₁
  refine (long_trace y (rate_nonneg N) i g).trans (mul_le_mul_of_nonneg_left ?_
    (sum_nonneg fun _ _ => (joint D.p).nonneg_E fun _ => sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q₁
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq ?_
  unfold late delayCost rate
  field_simp
  ring

end Layout
end Probe
end Gap

end PD3
