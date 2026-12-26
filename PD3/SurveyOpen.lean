module

public import PD3.SurveyCircle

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

theorem exit_or_terminal (e : z ∉ D.hiddenRows) (m : Live D.truePerm D.hiddenRows z)
    (far : ¬ EndsHere D G r z) : ∃ n, 2*r < G.dist z.2 (D.truePerm^[n] z).2 := by
  by_contra! w
  let k := lag D.truePerm D.hiddenRows z
  have b : D.truePerm^[k] z ∉ D.hiddenRows := by
    have u : k ≤ lag D.truePerm D.hiddenRows z := le_rfl
    generalize k = n at u ⊢
    cases n with
    | zero => exact e
    | succ n => exact before_lag u
  have f : D.truePerm (D.truePerm^[k] z) ∈ D.hiddenRows := by
    rw [← iterate_succ_apply' D.truePerm,iterate_succ_apply]
    exact m.mem
  apply far
  refine ⟨k+1,?_,fun i _ => (w i).trans (by omega)⟩
  rw [iterate_succ_apply']
  exact D.entering b f

open Real
variable (b : D.Sectioned G N f) (g : ∀ x, ∑ i, Z i x ^ 2 ≤ 1)
  (top : Moving.Top N t) (line : D.Usable G N r d)
include a v b g top line

theorem on_open (e : z ∉ D.hiddenRows) (m : Live D.truePerm D.hiddenRows z) :
    |stepCharge D f z * discrepancy D f Z s z| ≤
      if z ∈ D.slit h univ then √(rowError D G B j R r t l s f Z K low z.2) else 0 := by
  by_cases w : stepCharge D f z = 0
  · rw [w,zero_mul,abs_zero]
    split <;> positivity
  have u := step_in_slit v w
  rw [ite_eq_left u,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (step_le D b.1 z)).trans
    (le_sqrt_of_sq_le ?_)
  rw [sq_abs]
  by_cases j₀ : EndsHere D G r z
  · exact a.terminal_square v g f top line j₀
  refine le_trans ?_ (rowError_ge v B j R r t s f Z z.2)
  exact (a.mixed_outside v g f ((D.in_slit ..).mp u).2.1 e j₀
    (exit_or_terminal e m j₀)).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (district_nn ..)))

end Layout

end Survey
end Gap

end PD3
