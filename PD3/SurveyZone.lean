module

public import PD3.SurveyRows

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Survey
open Current Current.Damped Probe
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Survey I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}

open Probe.Layout
variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}
variable {t d : ℕ} {W : Finset X}
variable {Y : Finset (I × X)} {f : I → ℝ}
variable {ι : Type} [Fintype ι] {Z : ι → X → ℝ}

def zone (D : Survey I X) (G : Ground X) (r : ℕ) :=
  D.chosen.biUnion fun w => ball G w.2 (4*r)

theorem zone_card (C : Chart 3 N G) (D : Survey I X) (r : ℕ) :
    ((zone D G r).card:ℝ) ≤ D.chosen.card * size (4*r) := by
  unfold size
  exact_mod_cast card_biUnion_le_card_mul D.chosen (fun w => ball G w.2 (4*r))
    ((2*(4*r)+1)^3) (fun w _ => C.ball_card w.2 _)

theorem near_zone (C : Chart 3 N G) (e : EndsHere D G r z) :
    z.2 ∈ zone D G r := by
  obtain ⟨n,w,m⟩ := e
  exact mem_biUnion.mpr ⟨_,w,mem_ball.mpr ((C.symm ..).trans_le (m n le_rfl))⟩

theorem terminal_zero (p : ∀ t ∈ D.stops, u t = 0) (e : EndsHere D G r z) :
    u z ^ 2 ≤ D.expense G B j R r l u z.2 := by
  obtain ⟨n,w,m⟩ := e
  have c := D.local_path u (G := G) (x := z.2) (z := z) (r := 4*r) (n := n)
    fun i hi => m i hi.le
  rw [p _ (mem_union_left _ (D.choice w)),zero_sub,abs_neg] at c
  have k := pow_le_pow_left₀ (abs_nonneg _) c 2
  rw [sq_abs] at k
  unfold expense
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (Grid.charge_nonneg ..))
  exact k.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))

variable (g : ∀ x, ∑ i, Z i x ^ 2 ≤ 1)
include v g

theorem assembled_terminal (B j R : ℕ) (f : I → ℝ) (e : EndsHere D G r z) :
    (assembled D f Z z)^2 ≤ responseLoss D G B j R r l f Z z.2 := by
  exact (mix_scalar _ _ (g (D.C.edge z.1).x)).trans
    (sum_le_sum fun i _ => terminal_zero (D.response f (Z i)) (v.driven_zero _) e)

include a in
theorem coupling_square (f : I → ℝ) (top : Moving.Top N t) (line : D.Usable G N r d) (x : X) :
    D.coupling f Z s x ^ 2 ≤ squareLoss B j R r t K low * D.familyWork f Z := by
  rw [familyWork,mul_sum]
  refine (mix_scalar _ _ (g x)).trans (sum_le_sum fun i _ => ?_)
  have n : 1 ≤ d := a.span_pos line
  have w := a.pinned_local v (D.response f (Z i)) top (v.driven_idle _) (v.driven_zero _)
    line (T := 1) (n.trans line.2.1) (S := {x}) (by simp)
  simp only [sum_singleton,Nat.cast_one,one_pow,mul_one] at w
  exact w.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (div_le_self (anchor_nonneg B j R r t v.positive v.bound)
      (by exact_mod_cast n)) (by norm_num))) (D.bare_nonneg _))

end Layout

end Survey
end Gap

end PD3
