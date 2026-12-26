module

public import PD3.SpectrumModes
public import PD3.LegFull

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {D : Probe I X} {l : List I} {h : I → Bool} {f : I → ℝ}
  {C : Chart 3 N G} {q : ℝ} {s : X → X}
open Current.PeriodFlow
variable (D : Probe I X) (w : I → Bool) (x : X)

def multiplier (M : ℝ) (τ : ℕ) := 1 + M*(τ+1:ℝ)

theorem multiplier_pos (m : 0 ≤ M) (τ : ℕ) : 0 ≤ multiplier M τ := by
  unfold multiplier
  positivity

omit [DecidableEq X] in
theorem column (C : Chart 3 N G) (m : 0 ≤ M) (d : ℕ)
    (endp : Tent.RangeEnd N τ) (y : X) :
    (∑ i, coeff M d τ i * wave G τ i y ^ 2) ≤ multiplier M τ := by
  unfold multiplier
  rw [← mul_one (τ+1:ℝ)]
  refine sumCost_le G m d τ (fun g => g y ^ 2) (by norm_num) zero_le_one ?_
  intro i hi _
  have h := endp.small
  have v : (2:ℕ)^i ≤ 2^τ := Nat.pow_le_pow_right (by decide) hi
  have e : 0 < (2:ℕ)^i := by positivity
  exact (Tent.columns C e (by omega) y).trans
    ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_le_of_lt e))

omit [DecidableEq X] in
theorem vector_sum {α : Type} (C : Chart 3 N G) (m : 0 ≤ M) (d : ℕ)
    (endp : Tent.RangeEnd N τ) (U : Finset α) (a : α → ℝ) (z : α → X) :
    (∑ i, coeff M d τ i * (∑ k ∈ U, a k * wave G τ i (z k))^2) ≤
      multiplier M τ * (∑ k ∈ U, |a k|)^2 := by
  let R := ∑ k ∈ U, |a k|
  have h (i : Index X τ) :
      (∑ k ∈ U, a k * wave G τ i (z k))^2 ≤
        R * ∑ k ∈ U, |a k| * wave G τ i (z k)^2 := by
    refine Probe.weighted_cauchy _ _ _ _ (fun _ => abs_nonneg _)
      (fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) ?_
    intro k _
    rw [mul_pow,← mul_assoc,← _root_.sq,sq_abs]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (coeff_pos m d τ i)).trans ?_
  change _ ≤ multiplier M τ * R^2
  simp only [mul_left_comm _ R,← mul_sum]
  rw [mul_comm (multiplier M τ),_root_.sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => abs_nonneg _)
  simp only [mul_sum]
  rw [sum_comm]
  unfold R
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  simp only [mul_left_comm _ |a k|,← mul_sum]
  exact mul_le_mul_of_nonneg_left (column C m d endp _) (abs_nonneg _)

end Spectrum
end Gap

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {D : Probe I X} {l : List I} {h : I → Bool} {f : I → ℝ}
  {C : Chart 3 N G} {q : ℝ} {s : X → X}
open Current.PeriodFlow
variable (D : Probe I X) (w : I → Bool) (x : X)
variable (b : ∀ i, |f i| ≤ 1)
include b

omit [Fintype X] in
theorem actual_jump (z : I × X) :
    |row D.C₀.wiring (GateCharge.spatial D.C₀ f) w z| ≤ Leg.jump D.C w z := by
  unfold Leg.jump
  by_cases h : (D.C.edge z.1).Touch z.2 ∧ w z.1 = true
  · rw [ind_true h]
    exact (D.spatial_bound _ _ _).trans (b _)
  rw [ind_false h]
  obtain ⟨i,y⟩ := z
  change |GateCharge.spatial D.C₀ f (i,y) (D.C₀.perm w (i,y))| ≤ 0
  by_cases t : (D.C.edge i).Touch y
  · have g : w i = false := Bool.eq_false_iff.mpr (fun k => h ⟨t,k⟩)
    simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed,Circuit.action,g]
  rw [D.C₀.fixed _ _ _ t]
  simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed]

theorem full_arc (C : Chart 3 N G) (m : 0 ≤ M) (d : ℕ)
    (endp : Tent.RangeEnd N τ) :
    arcSize D.C₀.wiring (PeriodFlow.pins D.C univ) (coeff M d τ)
      (tests D G f τ) w (D.i₀,x) ≤
    multiplier M τ * Leg.count D.C w D.C.order x ^ 2 := by
  let Y := fun k => (wire D.C w)^[k] (t₀ D.C,x)
  let a := fun k => row D.C₀.wiring (GateCharge.spatial D.C₀ f) w (Y k)
  have u : (∑ k ∈ range (Fintype.card I), |a k|) ≤ Leg.count D.C w D.C.order x :=
    (sum_le_sum fun k _ => actual_jump D w b (Y k)).trans_eq (Leg.block_jump D.C w x)
  have eq (i) :
      stepFlow D.C₀.wiring (PeriodFlow.pins D.C univ) (tests D G f τ) w (D.i₀,x) i =
      ∑ k ∈ range (Fintype.card I), a k * wave G τ i (D.C.edge (Y k).1).x := by
    refine (Leg.short D.C w (row D.C₀.wiring (tests D G f τ i) w) x).trans ?_
    exact sum_congr rfl fun k _ => D.test_row _ _ _ _
  unfold arcSize quad
  simp only [eq]
  exact (vector_sum C m d endp _ a (fun k => (D.C.edge (Y k).1).x)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) u _)
      (multiplier_pos m τ))

theorem all_diagonal (C : Chart 3 N G) (m : 0 ≤ M) (d : ℕ)
    (endp : Tent.RangeEnd N τ) (e : ℕ) :
    Moment.diagonal D.C₀.wiring (PeriodFlow.pins D.C univ) (coeff M d τ)
      (tests D G f τ) w e ≤
    multiplier M τ ^ (e+1) * ∑ x, Leg.count D.C w D.C.order x ^ (2*(e+1)) := by
  have z : internal (D.C₀.wiring.perm w) (PeriodFlow.pins D.C univ) = ∅ := Leg.empty D.C w
  rw [Moment.diagonal,z,sum_empty,zero_add,PeriodFlow.pins,face,
    sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (qpos (coeff_pos m d τ) _) (full_arc D w x b C m d endp) _

end Spectrum
end Gap

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {D : Probe I X} {l : List I} {h : I → Bool} {f : I → ℝ}
  {C : Chart 3 N G} {q : ℝ} {s : X → X}
open Current.PeriodFlow
variable (D : Probe I X) (w : I → Bool) (x : X)

def legRate (s M : ℝ) (τ e : ℕ) :=
  multiplier M τ^(e+1) * (Leg.factor (2*(e+1))*Real.exp (64*s))

theorem legRate_pos (s : ℝ) (m : 0 ≤ M) (τ e : ℕ) : 0 ≤ legRate s M τ e := by
  have := multiplier_pos m τ
  unfold legRate Leg.factor
  positivity

theorem diag_average (b : ∀ i, |f i| ≤ 1) (C : Chart 3 N G) (m : 0 ≤ M) (d : ℕ)
    (endp : Tent.RangeEnd N τ) (e : ℕ) (p : I → Law Bool) {s₀ : ℝ}
    (u : ∀ i, (p i).mass true = q) (a : 0 ≤ q) (r : q ≤ 1/128)
    (L : List (List I)) (v : ∀ l ∈ L, G.Sweep D.C.edge l) (o : D.C.order = L.flatten)
    (k : L.length*q ≤ s₀) :
    (joint p).E (fun w => Moment.diagonal D.C₀.wiring (PeriodFlow.pins D.C univ)
      (coeff M d τ) (tests D G f τ) w e) ≤ legRate s₀ M τ e * vol X := by
  refine ((joint p).mono fun w => all_diagonal D w b C m d endp e).trans ?_
  rw [Law.const_mul,Law.sum,legRate,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (multiplier_pos m τ) _)
  refine (sum_le_sum fun x _ => Leg.moment D.C p u a r L v o k x (2*(e+1))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,vol,mul_comm]

theorem main_quad {α : Type} (m : 0 ≤ M) (d τ : ℕ)
    (y : Index α τ → ℝ) [Fintype α] :
    (y (.inl ()))^2 ≤ quad (coeff M d τ) y := by
  have h : coeff M d τ (Sum.inl () : Index α τ) = 1 := rfl
  rw [← one_mul ((y _)^2),← h]
  exact single_le_sum (f := fun i => coeff M d τ i * y i ^ 2)
    (fun i _ => mul_nonneg (coeff_pos m d τ i) (sq_nonneg _)) (mem_univ _)

omit [Fintype X] in
theorem test_main (G : Ground X) (f : I → ℝ) (τ : ℕ) :
    tests D G f τ (.inl ()) = GateCharge.spatial D.C₀ f :=
  congrArg (GateCharge.spatial D.C₀)
    (show D.weightedField f (fun _ => 1) = f by funext i; simp [Probe.weightedField])

theorem power_pos (f : I → ℝ) : 0 ≤ D.power f w :=
  add_nonneg (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem power_le_total (G : Ground X) (f : I → ℝ) (m : 0 ≤ M) (d τ : ℕ) :
    D.power f w ≤ total D.C₀.wiring D.P (coeff M d τ) (tests D G f τ) w := by
  unfold Probe.power measured deadSquares arcSum total Moment.signed Moment.cycles Moment.arcs
  rw [← test_main D G f τ]
  exact add_le_add (add_le_add (main_quad m d τ
    (closedFlow D.C₀.wiring D.P (tests D G f τ) w))
    (sum_le_sum fun C _ => main_quad m d τ (flow D.C₀.wiring (tests D G f τ) w C)))
    (sum_le_sum fun z _ => main_quad m d τ (stepFlow D.C₀.wiring D.P (tests D G f τ) w z))

end Spectrum
end Gap

end PD3
