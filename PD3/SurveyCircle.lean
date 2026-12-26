module

public import PD3.SurveyError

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

def stepCharge (D : Survey I X) (f : I → ℝ) :=
  row D.C₀.wiring (GateCharge.spatial D.C₀ f) D.w

def discrepancy (D : Survey I X) (f : I → ℝ) (Z : ι → X → ℝ) (s : X → X)
    (z : I × X) :=
  assembled D f Z z - D.coupling f Z s (D.C.edge z.1).x

omit [Fintype X] in
theorem step_le (D : Survey I X) (b : ∀ i, |f i| ≤ 1) (z : I × X) :
    |stepCharge D f z| ≤ 1 := (D.spatial_bound _ _ _).trans (b _)

include v in
theorem step_in_slit (m : stepCharge D f z ≠ 0) : z ∈ D.slit h univ := by

  exact Probe.Layout.step_in_slit v.toWindow m

theorem avoids (c : Closed D.truePerm Y) (l₀ : ∀ w ∈ Y, w ∉ D.hiddenRows)
    (e : z ∈ Y) : ¬ EndsHere D G r z := by
  rintro ⟨n,w,m₀⟩
  rw [← screen_root (π := D.truePerm) D.choice] at w
  refine l₀ _ ?_ (mem_inter.mp w).2
  clear w m₀
  induction n with
  | zero => exact e
  | succ n ih => rw [iterate_succ_apply',c]; exact ih

variable (b : D.Sectioned G N f) (g : ∀ x, ∑ i, Z i x ^ 2 ≤ 1)
include a v b g

theorem center_cycle (c : Cycle D.truePerm Y) (l₀ : ∀ z ∈ Y, z ∉ D.hiddenRows) :
    ∃ p : ℝ, (∑ z ∈ Y, stepCharge D f z) * p = 0 ∧
      ∀ z ∈ Y, z ∈ D.slit h univ →
        (discrepancy D f Z s z + p)^2 ≤ rowLoss D G B j R r l s f Z z.2 := by
  by_cases d : ∃ y ∈ Y, ∀ z ∈ Y, G.dist y.2 z.2 ≤ 2*r
  · obtain ⟨y,_,m⟩ := d
    refine ⟨D.coupling f Z s y.2, mul_eq_zero_of_left (a.zero_local v b c.1 y m) _, ?_⟩
    intro z hz tz
    have x := ((D.in_slit ..).mp tz).2.1
    have d₁ : G.dist z.2 (D.C.edge z.1).x ≤ 2*(2*r) := by
      have := a.inner
      have := a.outer
      have := G.step z.2 _ (v.edges z.1)
      rcases x with w|w <;> rw [w] at this ⊢ <;> simp only [G.self] at * <;> omega
    have d₂ : G.dist z.2 y.2 ≤ 2*(2*r) := (C.symm ..).trans_le ((m z hz).trans (by omega))
    have u := mixed_inside v g C B j R f c.1 m hz (l₀ z hz)
    have w := a.district_sq (D.coupling f Z s) d₁ d₂
    have q := shiftCost_nn D s f Z G z.2
    unfold rowLoss discrepancy
    linarith only [u,w,q,sq_nonneg (assembled D f Z z +
      (D.coupling f Z s (D.C.edge z.1).x - D.coupling f Z s y.2))]
  refine ⟨0,mul_zero _,?_⟩
  intro z hz tz
  have e : ∃ n, 2*r < G.dist z.2 (D.truePerm^[n] z).2 := by
    by_contra! e
    refine d ⟨z,hz,fun w hw => ?_⟩
    obtain ⟨n,rfl⟩ := escaped c hz hw
    exact e n
  rw [add_zero]
  exact (a.mixed_outside v g f ((D.in_slit ..).mp tz).2.1 (l₀ z hz) (avoids c.1 l₀ hz) e).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (district_nn ..)))

open Real


theorem on_circle (c : Cycle D.truePerm Y) (l₀ : ∀ z ∈ Y, z ∉ D.hiddenRows) :
    |∑ z ∈ Y, stepCharge D f z * discrepancy D f Z s z| ≤
      ∑ z ∈ Y, if z ∈ D.slit h univ then √(rowLoss D G B j R r l s f Z z.2) else 0 := by
  obtain ⟨p,j₀,y⟩ := a.center_cycle v b g c l₀
  have e : (∑ z ∈ Y, stepCharge D f z * discrepancy D f Z s z) =
      ∑ z ∈ Y, stepCharge D f z * (discrepancy D f Z s z + p) := by
    simp only [mul_add,sum_add_distrib,← sum_mul,j₀,add_zero]
  rw [e]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z hz => ?_)
  by_cases w : stepCharge D f z = 0
  · rw [w,zero_mul,abs_zero]
    split <;> positivity
  have j₁ := step_in_slit v w
  rw [ite_eq_left j₁,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (step_le D b.1 z)).trans
    (le_sqrt_of_sq_le (by rw [sq_abs]; exact y z hz j₁))

end Layout

end Survey
end Gap

end PD3
