module

public import PD3.SurveyOpen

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

open Real
def totalOff (D : Survey I X) (f : I → ℝ) (Z : ι → X → ℝ) (s : X → X) :=
  ∑ z ∈ D.hiddenRowsᶜ, stepCharge D f z * discrepancy D f Z s z

variable (b : D.Sectioned G N f) (g : ∀ x, ∑ i, Z i x ^ 2 ≤ 1)
  (top : Moving.Top N t) (line : D.Usable G N r d)
include a v b g top line

/-- Split off all entire cycles which never encounter a revealed row.
The rest pays for local boundary effects only on the union of pin balls. -/
theorem totalOff_bound :
    |totalOff D f Z s| ≤ ∑ z ∈ D.slit h univ, √(rowError D G B j R r t l s f Z K low z.2) := by
  let M := rowError D G B j R r t l s f Z K low
  let u (z : I × X) := if z ∈ D.slit h univ then √(M z.2) else 0
  have w : (∑ z, u z) = ∑ z ∈ D.slit h univ, √(rowError D G B j R r t l s f Z K low z.2) := by
    simp [u,M]
  have o : dead D.truePerm D.hiddenRows ⊆ D.hiddenRowsᶜ :=
    fun _ hz => mem_compl.mpr (fun q => disjoint_left.mp (dead_disjoint ..) q hz)
  rw [← w,totalOff]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ D.hiddenRowsᶜ)
    (fun z _ _ => by unfold u; split <;> positivity))
  rw [← sum_sdiff o,← sum_sdiff o]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z hz => ?_)
    obtain ⟨p,e⟩ := mem_sdiff.mp hz
    exact a.on_open v b g top line (mem_compl.mp p) (not_not.mp (mt mem_dead.mpr e))
  rw [← internal_sum,← internal_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun Y y => ?_)
  obtain ⟨k,c⟩ := internal_iff.mp y
  refine (a.on_circle v b g c (fun z hz => mem_compl.mp (o (k hz)))).trans ?_
  refine sum_le_sum fun z _ => ?_
  unfold u M
  split
  · exact Real.sqrt_le_sqrt (rowError_ge v B j R r t s f Z z.2)
  exact le_rfl

theorem totalOff_square {A : ℝ} {m₀ : ℕ} (cap : D.chosen.card ≤ m₀)
    (m : G.energy ∅ (D.coupling f Z s) ≤ A * D.familyWork f Z) :
    totalOff D f Z s ^ 2 ≤ K^2 * openPrice B j R r t K low A m₀ * vol X * D.familyWork f Z := by
  let M := rowError D G B j R r t l s f Z K low
  let H := D.slit h univ
  have e (x) : 0 ≤ M x := (rowLoss_nn ..).trans (rowError_ge v B j R r t s f Z x)
  have d := sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℝ)) (fun z => √(M z.2))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_sqrt (e _)] at d
  have u := pow_le_pow_left₀ (abs_nonneg _) (a.totalOff_bound v b g top line) 2
  rw [sq_abs] at u
  have k := (v.toWindow.slit_total M e).trans (mul_le_mul_of_nonneg_left (a.rowError_total v cap t m) v.bound)
  have y := v.bound
  refine (u.trans d).trans ((mul_le_mul v.toWindow.slit_volume k
    (sum_nonneg fun z _ => e z.2) (by unfold vol; positivity)).trans_eq ?_)
  ring

end Layout

end Survey
end Gap

end PD3
