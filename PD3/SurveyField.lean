module

public import PD3.SurveyBundle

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

def testCost (f : I → ℝ) (u : X → ℝ) :=
  Current.energy D.frozen D.p D.stops (mask D.hiddenRows (D.test f u))

theorem testCost_nonneg (f : I → ℝ) (u : X → ℝ) : 0 ≤ D.testCost f u :=
  sum_nonneg fun _ _ => (joint D.p).nonneg_E fun _ => sq_nonneg _

variable (f : I → ℝ) (g : X → ℝ)

/-- The field is indexed by the positively oriented end of the bond
for both crossing directions. -/
def current (x : X) :=
  ∑ z ∈ D.hiddenRows, row D.C₀.wiring (GateCharge.spatial D.C₀ f) D.w z *
    ind ((D.C.edge z.1).x = x)

def signed (g : X → ℝ) := totalFlow D.C₀.wiring (D.test f g) D.hiddenRows D.w

def source (g : X → ℝ) := D.forcedRow (D.weightedField f g)
def response (g : X → ℝ) := D.driven (D.weightedField f g)

theorem current_eq :
    (∑ x, D.current f x * g x) = D.signed f g := by
  simp only [current,signed,totalFlow,row,sum_mul,D.test_row]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp [ind]

theorem uniform_eq :
    (∑ x, D.current f x) =
      totalFlow D.C₀.wiring (GateCharge.spatial D.C₀ f) D.hiddenRows D.w := by
  have h := D.current_eq f (fun _ => 1)
  simpa only [signed,test,show D.weightedField f (fun _ => 1) = f by funext i; simp [weightedField],mul_one]
    using h

theorem total_source :
    ∑ z, D.source f g z = -D.signed f g := by
  simpa only [Pi.zero_apply,sum_const_zero,add_zero] using!
    GateCharge.forced_balance D.C₀ (D.weightedField f g) D.hiddenRows D.w 0

theorem source_eq (z : I × X) :
    D.source f g z = D.forcedRow f z * g (D.C.edge z.1).x := by
  simp only [source,forcedRow,GateCharge.forced,row,Pi.zero_apply,add_zero,
    show GateCharge.spatial D.C₀ (D.weightedField f g) = D.test f g from rfl,D.test_row]
  split_ifs <;> simp

theorem source_le (b : ∀ i, |f i| ≤ 1) (z : I × X) :
    D.source f g z ^ 2 ≤ g (D.C.edge z.1).x ^ 2 := by
  have e : |D.forcedRow f z| ≤ 1 := by
    simp only [forcedRow,GateCharge.forced,row,Pi.zero_apply,add_zero]
    split_ifs
    · norm_num
    · exact (D.spatial_bound _ _ _).trans (b _)
    norm_num
  rw [D.source_eq,← sq_abs,abs_mul]
  exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) e) 2).trans_eq (sq_abs _)

theorem split_source (φ : X → ℝ) :
    (∑ z, D.source f g z * φ (D.C.edge z.1).x) =
      -(∑ x, D.current f x * (g x * φ x)) := by
  rw [D.current_eq,← D.total_source]
  simp only [D.source_eq,mul_assoc]


theorem source_zero {z : I × X} (a : z ∈ D.hiddenRows) : D.source f g z = 0 := by
  simp [source,forcedRow,GateCharge.forced,a]

def offset (s : X → X) (u : I × X → ℝ) (z : I × X) :=
  u z - D.potentialAt u (s (D.C.edge z.1).x)

theorem response_work (a : D.Active) (s : X → X) :
    D.bareWork (D.response f g) =
      2 * ((∑ z, D.source f g z * D.offset s (D.response f g) z) -
       ∑ x, D.current f x * (g x * D.potentialAt (D.response f g) (s x))) := by
  have e : D.bareWork (D.response f g) =
      2 * ∑ z, D.source f g z * D.response f g z := by
    unfold bareWork response driven source
    rw [potential_work (D.frozen_grounded a)]
    simp only [drift,row,Current.charge,Law.const]
    exact congrArg (2*·) (sum_congr rfl fun _ _ => mul_comm ..)
  rw [e]
  simp only [offset,mul_sub,sum_sub_distrib]
  have j := D.split_source f g (D.potentialAt (D.response f g) ∘ s)
  simp only [comp_apply] at j
  rw [j,mul_neg,sub_neg_eq_add,add_sub_cancel_right]

end Survey
end Gap

end PD3
