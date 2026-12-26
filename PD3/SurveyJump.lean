module

public import PD3.SurveyOff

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

def freeHits (D : Survey I X) :=
  univ.filter fun i => i ∉ D.hiddenBits ∧ D.w i = true

def jumpAt (D : Survey I X) (u : I × X → ℝ) (i : I) :=
  u (i,(D.C.edge i).x) - u (i,(D.C.edge i).y)

def freeJump (D : Survey I X) (f : I → ℝ) (Z : ι → X → ℝ) :=
  ∑ i ∈ freeHits D, f i * jumpAt D (assembled D f Z) i

theorem dropped_free (D : Survey I X) (f : I → ℝ) (u : I × X → ℝ) :
    (∑ z ∈ D.hiddenRowsᶜ, stepCharge D f z * u z) =
      ∑ z, D.forcedRow f z * u z +
      ∑ i ∈ freeHits D, f i * jumpAt D u i := by
  have e (z) : (if z ∈ D.hiddenRowsᶜ then stepCharge D f z else 0) =
      stepCharge D (GateCharge.off D.hiddenBits f) z + D.forcedRow f z := by
    have t := GateCharge.residual_row D.C₀ f D.hiddenRows D.w D.w 0 z
    simp only [row,Current.charge,mask,Pi.zero_apply,add_zero,D.frozen_self] at t
    unfold stepCharge forcedRow
    by_cases b : z ∈ D.hiddenRows <;> simpa [b,row] using! t
  have d : (∑ z ∈ D.hiddenRowsᶜ, stepCharge D f z * u z) =
      ∑ z, (if z ∈ D.hiddenRowsᶜ then stepCharge D f z else 0) * u z := by
    simp only [ite_mul, zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [d]
  simp only [e,add_mul,sum_add_distrib]
  rw [add_comm,add_right_inj,Fintype.sum_prod_type,freeHits,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [GateCharge.pair_sum D.C₀ (i := i) _ (fun x a => by
    simp [stepCharge,row,GateCharge.spatial,GateCharge.weight,GateCharge.signed,
      (not_or.mp a).1,(not_or.mp a).2])]
  by_cases d : i ∈ D.hiddenBits <;> cases g : D.w i <;>
    simp [stepCharge,row,GateCharge.spatial,GateCharge.weight,GateCharge.signed,
      Circuit.wiring,Circuit.action,GateCharge.off,g,d,jumpAt,
      show D.C₀.edge i = D.C.edge i from rfl,(D.C.edge i).ne,(D.C.edge i).ne.symm]
  ring

theorem discrepancy_jump (D : Survey I X) (f : I → ℝ) (Z : ι → X → ℝ) (s : X → X) (i : I) :
    jumpAt D (discrepancy D f Z s) i = jumpAt D (assembled D f Z) i := by
  simp [jumpAt,discrepancy]

theorem discrepancy_split (D : Survey I X) (f : I → ℝ) (Z : ι → X → ℝ) (s : X → X) :
    totalOff D f Z s = D.errorTerm f Z s univ + freeJump D f Z := by
  rw [totalOff,dropped_free,errorTerm,sum_comm]
  simp only [discrepancy_jump,freeJump]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  simp only [discrepancy,assembled,coupling,D.source_eq,offset,mul_sub,← sum_sub_distrib,
    mul_sum,mul_assoc]

include v in
theorem work_split (f : I → ℝ) (Z : ι → X → ℝ) (s : X → X) :
    D.familyWork f Z = 2 * (totalOff D f Z s - freeJump D f Z -
      ∑ x, D.current f x * D.coupling f Z s x) := by
  rw [discrepancy_split,add_sub_cancel_right]
  unfold familyWork
  simp only [D.response_work f _ v.active s,← mul_sum,sum_sub_distrib]
  unfold errorTerm coupling
  congr 2
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum ..).symm

end Layout

end Survey
end Gap

end PD3
