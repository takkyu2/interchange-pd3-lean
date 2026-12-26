module

public import PD3.CenterCycle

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


variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}

variable {t : ℕ}

variable {Y : Finset (I × X)} {f : I → ℝ}

variable {ι : Type} [Fintype ι] {Z : ι → X → ℝ}

def totalOff (D : Probe I X) (f : I → ℝ) (Z : ι → X → ℝ) (s : X → X) :=
  ∑ z ∈ D.unmarkedᶜ, stepCharge D f z * discrepancy D f Z s z

theorem opposite_loops : D.unmarkedᶜ = dead D.truePerm D.unmarked := by
  have c : Closed D.truePerm D.unmarkedᶜ := by
    intro z
    rw [mem_compl,mem_compl,closed_dead D.truePerm D.P z]
  exact Subset.antisymm (c.sub_dead disjoint_compl_right)
    (fun _ hz => mem_compl.mpr (fun q => disjoint_left.mp (dead_disjoint ..) q hz))

open Real
variable (b : D.Sectioned G N f) (g : ∀ x, ∑ i, Z i x ^ 2 ≤ 1)
include a v b g

theorem on_circle (c : Cycle D.truePerm Y) (l₀ : ∀ z ∈ Y, z ∉ D.unmarked) :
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

theorem totalOff_bound :
    |totalOff D f Z s| ≤ ∑ z ∈ D.slit h univ, √(rowLoss D G B j R r l s f Z z.2) := by
  let u z := if z ∈ D.slit h univ then √(rowLoss D G B j R r l s f Z z.2) else 0
  have t : (∑ z, u z) = ∑ z ∈ D.slit h univ, √(rowLoss D G B j R r l s f Z z.2) := by
    simp [u]
  rw [← t,totalOff]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ D.unmarkedᶜ)
    (fun z _ _ => by unfold u; split <;> positivity))
  rw [opposite_loops,← internal_sum,← internal_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun Y y => ?_)
  obtain ⟨k,c⟩ := internal_iff.mp y
  exact a.on_circle v b g c fun z hz => mem_compl.mp ((opposite_loops (D := D)).symm ▸ k hz)

theorem totalOff_square {A : ℝ}
    (m : G.energy ∅ (D.coupling f Z s) ≤ A * D.familyWork f Z) :
    totalOff D f Z s ^ 2 ≤ K^2 * shiftPrice B j R r K low A * vol X * D.familyWork f Z := by
  let M := rowLoss D G B j R r l s f Z
  let H := D.slit h univ
  have e (x) : 0 ≤ M x := rowLoss_nn ..
  have d := sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℝ)) (fun z => √(M z.2))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_sqrt (e _)] at d
  have u := pow_le_pow_left₀ (abs_nonneg _) (a.totalOff_bound v b g) 2
  rw [sq_abs] at u
  have k := (v.slit_total M e).trans (mul_le_mul_of_nonneg_left (a.rowLoss_total v m) v.bound)
  have y := v.bound
  refine (u.trans d).trans ((mul_le_mul v.slit_volume k
    (sum_nonneg fun z _ => e z.2) (by unfold vol; positivity)).trans_eq ?_)
  ring

end Layout
end Probe
end Gap

end PD3
