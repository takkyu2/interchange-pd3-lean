module

public import PD3.ResolMeter
public import PD3.FamilyCost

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

open GateCharge
variable (f : I → ℝ) (U : I × X → ℝ)

def freeField := spatial D.C₀ (off D.locked f)

theorem drift_decomp (w : ∀ z ∈ D.cut, U z = 0) :
    (∑ z, drift D.bare D.p (spatial D.C₀ f) z * U z) =
      (∑ z, U z * drift D.bare D.p (D.freeField f) z) + ∑ z, D.forcedRow f z * U z := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases d : z ∈ D.unmarked
  · simp [w z (mem_union_right _ d)]
  have t (v) : row D.bare (spatial D.C₀ f) v z =
      row D.bare (D.freeField f) v z + D.forcedRow f z := by
    have i := residual_row D.C₀ f D.unmarked D.w v 0 z
    simpa only [mask,d,↓reduceIte,Pi.zero_apply,add_zero,row,Current.charge] using! i
  rw [drift,drift]
  simp only [t,Law.add,Law.const]
  ring

namespace Window
variable {D} (v : D.Window G l h K low)
include v

theorem split_bound (b : ∀ i, |f i| ≤ 1) :
    freshEnergy D.bare D.p (GateCharge.split D.C₀ D.p (off D.locked f)) ≤ K * vol X := by
  have e : ∀ z y : I × X, z.1 ∈ D.locked →
      GateCharge.split D.C₀ D.p (off D.locked f) z y = 0 := by
    intro z y t
    simp [GateCharge.split,weight,GateCharge.signed,off,t]
  rw [leave_square D.C₀ D.p D.w e]
  unfold GateCharge.split
  rw [weight_square]
  have g := v.free_unit f b (fun _ => 1)
  simp only [freeCost,show D.weightedField f (fun _ => 1) = f by funext i; simp [weightedField],mul_one,one_pow,sum_const,nsmul_eq_mul] at g
  apply le_trans _ (g.trans v.candidates)
  refine sum_le_sum fun i _ => ?_
  let y := off D.locked f i
  have m := (v.inactive i).1
  have t := (D.p i).bool_norm
  have nn : 0 ≤ (D.p i).mass true / (D.p i).mass false * y^2 :=
    mul_nonneg (div_nonneg ((D.p i).nonneg _) m.le) (sq_nonneg _)
  apply le_trans _ (show (D.p i).mass true / (D.p i).mass false * y^2 / 2 ≤ _ from
    half_le_self nn)
  apply le_of_eq
  unfold y
  rw [show (D.p i).mass true = 1 - (D.p i).mass false by linarith only [t]]
  field_simp
  ring

theorem free_action (b : ∀ i, |f i| ≤ 1) (w : ∀ z ∈ D.cut, U z = 0) :
    (∑ z, U z * drift D.bare D.p (D.freeField f) z)^2 ≤ K * vol X * D.bareWork U := by
  let B := GateCharge.split D.C₀ D.p (off D.locked f)
  have i : Represents D.bare D.p D.cut (D.freeField f) B :=
    leave_div D.C₀ D.p (A := D.locked) (f := spatial D.C₀ (off D.locked f))
      (F := GateCharge.split D.C₀ D.p (off D.locked f)) D.w
      (fun z y t => by simp [spatial,weight,GateCharge.signed,off,t])
      (fun z y t => by simp [GateCharge.split,weight,GateCharge.signed,off,t])
      (transfer D.C₀ D.p (fun i => (v.inactive i).1) _ _)
  rw [← i U w]
  have g := expectation_cs D.bare D.p B (fun z y => U z - U y)
  rw [Law.sum] at g
  have q : freshEnergy D.bare D.p (fun z y => U z - U y) = D.bareWork U := by
    exact sum_congr rfl fun z _ => (joint D.p).congr fun _ => sub_sq_comm ..
  rw [q] at g
  exact g.trans (mul_le_mul_of_nonneg_right (v.split_bound f b) (D.bare_nonneg U))

theorem locked_action (s : X → X) (r : ℕ) :
    (∑ z, D.forcedRow f z * U z) =
      (∑ z ∈ D.outerPorts G r h, D.forcedRow f z * D.offset s U z) +
      (∑ z ∈ D.innerPorts G r h, D.forcedRow f z * D.offset s U z) -
      ∑ x, D.current f x * (D.potentialAt U ∘ s) x := by
  have a := v.restrict_source f (fun _ => 1) (D.offset s U)
  have b := D.split_source f (fun _ => 1) (D.potentialAt U ∘ s)
  simp only [D.source_eq,mul_one,one_mul] at a b
  rw [outerPorts,sum_sdiff (D.inner_subset (G := G) (r := r) (h := h)),← a]
  simp only [offset,mul_sub,sum_sub_distrib,comp_apply] at b ⊢
  linarith only [b]


omit v in
theorem offset_action (b : ∀ i, |f i| ≤ 1) (s : X → X)
    {P : Finset (I × X)} {M : ℝ}
    (n : ∑ z ∈ P, D.offset s U z ^ 2 ≤ M) :
    (∑ z ∈ P, D.forcedRow f z * D.offset s U z)^2 ≤ P.card * M := by
  apply (sum_mul_sq_le_sq_mul_sq P _ _).trans
  refine mul_le_mul ?_ n (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  refine (sum_le_card_nsmul _ _ 1 ?_).trans_eq (by simp)
  intro z _
  simpa only [D.source_eq,mul_one,one_pow] using D.source_le f (fun _ => 1) b z

end Window
end Probe
end Gap

end PD3
