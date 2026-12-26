module

public import PD3.MatchLoop

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Current Conduct Canopy
set_option synthInstance.maxSize 512
namespace Panel
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H K : ℕ} {x y : X}
  {L p : ℝ} {D : Probe I X} {l m : List I}
  {h : I → Bool} {u : I × X → ℝ} {z : I × X}

open Probe.Layout
variable (D : Probe I X) (f : I → ℝ) (u c : I × X → ℝ)

def realized (z : I × X) := Current.row D.bare (D.bias f) D.w z

def earned (t : ℝ) (z : I × X) :=
  (D.p z.1).E (fun b => D.bias f z (branch D b z) ^ 2 +
    2 * D.bias f z (branch D b z) * (u (branch D b z) - u z)) +
  2 * realized D f z * (u z - t - c z)

def adjust (i : I) :=
  ((D.p i).mass true - ind (D.w i = true)) * GateCharge.off D.locked f i

def toll (t : ℝ) (i : I) := (∑ x, earned D f u c t (i,x)) + 2 * adjust D f i * jumpAt D u i

def flow (i : I) := -(∑ x, realized D f (i,x))

theorem realized_eq (z : I × X) :
    realized D f z = if z ∈ D.unmarked then 0 else stepCharge D f z := by
  simp only [realized,Current.row,Probe.bias,mask,D.bare_self,stepCharge]; rfl

theorem realized_sum :
    (∑ z, realized D f z * u z) = played D f u := by
  simp only [realized_eq,ite_mul,zero_mul,played]
  simp [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext z
  simp [Probe.unmarked]

theorem adjust_sum : (∑ i, adjust D f i * jumpAt D u i) = redraw D f u := by
  rw [redraw,refreshed_eq,played_eq,add_sub_add_left_eq_sub,← sum_sub_distrib]
  simp only [adjust,sub_mul]

theorem flow_eq (t : X → ℝ) :
    (∑ i, flow D f i * t (D.C.edge i).x) = ∑ x, D.current f x * t x := by
  have y : (∑ z, stepCharge D f z * t (D.C.edge z.1).x) = 0 := by
    suffices (∑ z, Current.row D.C₀.wiring (D.test f t) D.w z) = 0 by
      simpa only [Current.row,D.test_row,stepCharge] using! this
    exact GateCharge.total_zero D.C₀ 0 (D.weightedField f t) D.w
  have w := sum_add_sum_compl D.unmarked (fun z => stepCharge D f z * t (D.C.edge z.1).x)
  rw [y] at w
  have q : (∑ z ∈ D.unmarked, stepCharge D f z * t (D.C.edge z.1).x) =
      ∑ x, D.current f x * t x := by
    rw [D.current_eq]
    simp only [Probe.signed,deadFlow,totalFlow,Current.row,D.test_row,stepCharge]
    rfl
  rw [← q]
  have a := realized_sum D f (fun z => t (D.C.edge z.1).x)
  rw [Fintype.sum_prod_type] at a
  simp only [flow,neg_mul,sum_mul,sum_neg_distrib]
  rw [a]
  exact (eq_neg_of_add_eq_zero_left w).symm

theorem earned_sum (h : played D f c = 0) :
    (∑ z, earned D f u c 0 z) =
      freshEnergy D.bare D.p (D.bias f) + 2*destination D f u - 2*redraw D f u := by
  have a (z) : (D.p z.1).E (fun b => D.bias f z (branch D b z) ^ 2 +
      2 * D.bias f z (branch D b z) * (u (branch D b z) - u z)) =
      (joint D.p).E (fun w => Current.row D.bare (D.bias f) w z ^ 2) +
      2*(joint D.p).E (fun w => Current.row D.bare (D.bias f) w z * u (D.bare.perm w z)) -
      2*(Current.drift D.bare D.p (D.bias f) z * u z) := by
    rw [← one_bit D z (fun y => D.bias f z y ^ 2 + 2*D.bias f z y*(u y - u z))]
    unfold Current.drift
    rw [← Law.mul_const,← Law.const_mul,← Law.const_mul,← Law.add,← Law.sub]
    refine Law.congr _ fun w => ?_
    unfold Current.row
    ring
  simp only [earned,a]
  simp only [sub_zero,mul_assoc,mul_sub,sum_add_distrib,sum_sub_distrib,← mul_sum,
    realized_sum,h]
  unfold freshEnergy destination redraw refreshed
  ring

theorem toll_sum (h : played D f c = 0) :
    (∑ i, toll D f u c 0 i) =
      freshEnergy D.bare D.p (D.bias f) + 2*destination D f u := by
  unfold toll
  simp only [mul_assoc,sum_add_distrib,← mul_sum,adjust_sum]
  rw [← Fintype.sum_prod_type (earned D f u c 0),earned_sum D f u c h,sub_add_cancel]

theorem toll_move (t a : ℝ) (i : I) :
    toll D f u c t i = toll D f u c a i + 2 * flow D f i * (t-a) := by
  have w (z : I × X) : earned D f u c t z =
      earned D f u c a z - 2 * realized D f z * (t-a) := by
    unfold earned
    ring
  simp only [toll,w,flow,sum_sub_distrib,← sum_mul,← mul_sum]
  ring

end Panel
end Gap.Sync

end PD3
