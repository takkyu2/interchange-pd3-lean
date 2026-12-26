module

public import PD3.PortJourney
public import PD3.ResolDrift

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Current
variable (D : Probe I X) {ψ : X → X} {Z : Finset X} {l m : List I}
  {h : I → Bool} {K q : ℝ} {u : I × X → ℝ} {z : I × X}

open Probe.Layout
variable {Y : Finset (I × X)} {f : I → ℝ} {η : X → ℕ}

def unlocked (D : Probe I X) (h : I → Bool) := univ.filter fun i => i ∉ D.locked ∧ h i = true

def candidates (h : I → Bool) := Flags.count univ h

theorem in_unlocked {i : I} : i ∈ unlocked D h ↔ i ∉ D.locked ∧ h i = true := by
  simp [unlocked]

theorem unlocked_le (D : Probe I X) (h : I → Bool) :
    (unlocked D h).card ≤ candidates h := by
  apply card_le_card
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,((in_unlocked D).mp hi).2⟩


namespace Thin
variable {D} (v : Thin D h p) (U : I × X → ℝ)
include v
theorem jump_heat {i : I} (w : i ∈ unlocked D h) :
    p * jumpAt D U i ^ 2 ≤ 4 * ∑ x, D.heatAt U (i,x) := by
  have c := (mem_filter.mp w).2.1
  have g : ∀ b, p ≤ (D.p i).mass b := by rw [v.rates]; exact Flags.both v.positive v.half ((in_unlocked D).mp w).2
  let e := D.C.edge i
  have t (b) (x : X) : p * (U (D.bare.perm (fun _ => b) (i,x)) - U (i,x))^2 ≤
      ∑ y, D.heatAt U (i,y) :=
    ((mul_le_mul_of_nonneg_right (g b) (sq_nonneg _)).trans
      (D.heat_lower U i x (fun _ => b))).trans
      (single_le_sum (f := fun y => D.heatAt U (i,y)) (fun y _ => D.heat_nonneg U _) (mem_univ x))
  have e₁ : D.bare.perm (fun _ => true) (i,e.x) = (D.C₀.next i,e.y) := by
    change D.C₀.perm (blend D.locked D.w (fun _ => true)) (i,(D.C₀.edge i).x) =
      (D.C₀.next i,(D.C₀.edge i).y)
    simp [Circuit.action,blend,c]
  have e₂ : D.bare.perm (fun _ => false) (i,e.y) = (D.C₀.next i,e.y) := by
    change D.C₀.perm (blend D.locked D.w (fun _ => false)) (i,e.y) = _
    simp [Circuit.action,blend,c]
  have x := t true e.x
  have y := t false e.y
  rw [e₁] at x
  rw [e₂] at y
  change p*(U (i,e.x) - U (i,e.y))^2 ≤ _
  linarith only [x,y,mul_nonneg v.positive.le
    (sq_nonneg (2*U (D.C₀.next i,e.y) - U (i,e.x) - U (i,e.y)))]

theorem jump_sum :
    ∑ i ∈ unlocked D h, jumpAt D U i ^ 2 ≤ (4/p)*D.bareWork U := by
  have p := v.positive
  rw [div_mul_eq_mul_div,le_div_iff₀' p,← D.bill_sum,mul_sum]
  unfold Probe.bill
  conv_rhs => rw [sum_comm,mul_sum]
  refine (sum_le_sum fun i w => jump_heat v U w).trans ?_
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  exact fun i _ _ => mul_nonneg (by norm_num) (sum_nonneg fun x _ => D.heat_nonneg U _)


omit [DecidableEq X] [Fintype X] in
theorem enabled {w : I → Bool} (m : 0 < (joint D.p).mass w) {i} (g : w i = true) :
    h i = true := Flags.status (p := p) (by rwa [← v.rates]) g

theorem weighted_jump {t : I → ℝ} (m : ∀ i, |t i| ≤ 1) :
    (∑ i ∈ unlocked D h, t i * jumpAt D U i)^2 ≤
      candidates h * ((4/p)*D.bareWork U) := by
  refine (sum_mul_sq_le_sq_mul_sq ..).trans
    (mul_le_mul ?_ (v.jump_sum U) (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  refine (sum_le_card_nsmul _ _ 1 (fun i _ => ?_)).trans ?_
  · rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (m i) 2
  rw [nsmul_eq_mul,mul_one]
  exact_mod_cast unlocked_le D h

end Thin

theorem open_sum (f : I → ℝ) (u : I × X → ℝ) (w : I → Bool) :
    (∑ z, row D.bare (D.bias f) w z * u z) =
      (∑ z, D.forcedRow f z * u z) +
        ∑ i, ind (w i = true) * GateCharge.off D.locked f i * jumpAt D u i := by
  have t (z) : row D.bare (D.bias f) w z =
      row D.C₀.wiring (D.freeField f) w z + D.forcedRow f z := by
    have s := GateCharge.residual_row D.C₀ f D.unmarked D.w w 0 z
    rw [← GateCharge.leave D.C₀ (A := D.locked) D.w w z (f := D.freeField f) (by
      intro a y b
      simp [Probe.freeField,GateCharge.spatial,GateCharge.weight,GateCharge.signed,GateCharge.off,b])]
    simpa only [Pi.zero_apply,add_zero] using! s
  simp only [t,add_mul,sum_add_distrib]
  rw [add_comm,add_right_inj,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [GateCharge.pair_sum D.C₀ (i := i) _ (fun x a => by
    simp [row,Probe.freeField,GateCharge.spatial,GateCharge.weight,GateCharge.signed,
      (not_or.mp a).1,(not_or.mp a).2])]
  cases g : w i <;>
    simp [row,Probe.freeField,GateCharge.spatial,GateCharge.weight,GateCharge.signed,
      Circuit.wiring,Circuit.action,g,jumpAt,ind,
      show D.C₀.edge i = D.C.edge i from rfl,(D.C.edge i).ne,(D.C.edge i).ne.symm]
  ring

end Conduct
end Gap

end PD3
