module

public import PD3.Parts
public import PD3.RowCost

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Current

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (S : Schedule I X) (w : I → Bool) {P : Finset X} {x : X}

def turn (S : Schedule I X) (w : I → Bool) : Equiv.Perm X :=
  Equiv.ofBijective (S.spatial w) (Finite.injective_iff_bijective.mp (by
    intro x y e
    have g := (S.repeat_period w 1 x).trans
      ((show (_, (S.spatial w)^[1] x) = (S.circuit.first,(S.spatial w)^[1] y) by
        simp [e]).trans (S.repeat_period w 1 y).symm)
    exact (Prod.mk.inj ((S.circuit.perm w).injective.iterate _ g)).2))

theorem live_slice (P : Finset X) (x : X) :
    Live (S.circuit.perm w) (face S.circuit.first P) (S.circuit.first,x) ↔
    Live (turn S w) P x := by
  constructor
  · rintro ⟨k,h⟩
    rw [← iterate_succ_apply] at h
    obtain ⟨z,hz,e⟩ := mem_image.mp h
    obtain ⟨n,r,b⟩ := Gap.first_phase S w e.symm
    cases n with
    | zero => simp at r
    | succ n => exact ⟨n,b.symm ▸ hz⟩
  rintro ⟨k,h⟩
  have a : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨S.circuit.first⟩
  have t : 0 < Fintype.card I * (k+1) := by positivity
  refine ⟨Fintype.card I * (k+1)-1,?_⟩
  rw [← iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel t,S.repeat_period]
  exact (in_face ..).mpr ⟨rfl,h⟩

theorem slice_dead (P : Finset X) :
    slice S.circuit.first (dead (S.circuit.perm w) (face S.circuit.first P)) =
      dead (turn S w) P := by
  ext x
  simp [live_slice]

theorem lag_time (h : x ∈ P) :
    lag (S.circuit.perm w) (face S.circuit.first P) (S.circuit.first,x)+1 =
    Fintype.card I * (lag (turn S w) P x+1) := by
  have d := (pin_live (S.circuit.perm w) ((in_face S.circuit.first _ x P).mpr ⟨rfl,h⟩)).mem
  rw [← iterate_succ_apply] at d
  obtain ⟨z,hz,e⟩ := mem_image.mp d
  obtain ⟨n,r,b⟩ := Gap.first_phase S w e.symm
  have a : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨S.circuit.first⟩
  apply le_antisymm
  · let k := lag (turn S w) P x
    have t : 0 < Fintype.card I * (k+1) := by positivity
    have y : (S.circuit.perm w)^[Fintype.card I*(k+1)-1] (S.circuit.perm w (S.circuit.first,x))
        ∈ face S.circuit.first P := by
      rw [← iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel t,S.repeat_period]
      exact (in_face ..).mpr ⟨rfl,(pin_live (turn S w) h).mem⟩
    exact (Nat.succ_le_succ (lag_le y)).trans_eq (Nat.sub_add_cancel t)
  rw [Nat.succ_eq_add_one] at r
  rw [r]
  apply Nat.mul_le_mul_left
  cases n with
  | zero => simp at r
  | succ n =>
    exact Nat.succ_le_succ (lag_le (π := turn S w) (x := x) (k := n) (P := P) (b.symm ▸ hz))

theorem slice_arc (h : x ∈ P) :
    slice S.circuit.first (inputs (S.circuit.perm w) (face S.circuit.first P)
      (S.circuit.first,x)) = inputs (turn S w) P x := by
  ext y
  rw [in_slice,inputs,lag_time S w h,inputs]
  constructor
  · intro d
    obtain ⟨k,hk,t⟩ := mem_image.mp d
    obtain ⟨n,rfl,b⟩ := Gap.first_phase S w t
    exact mem_image.mpr ⟨n,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp hk)),b⟩
  intro d
  obtain ⟨k,hk,rfl⟩ := mem_image.mp d
  have a : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨S.circuit.first⟩
  exact mem_image.mpr ⟨Fintype.card I*k,mem_range.mpr
    (Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) a),S.repeat_period ..⟩

namespace Gap.Probe

variable (D : Probe I X)

theorem slice_read (b : D.B = univ) :
    slice D.i₀ D.read = dead D.period D.marked ∪ inputs D.period D.marked D.x := by
  have y : D.Q = D.P := by simp [Q,stop,b,face,P]
  change slice D.i₀ (dead D.truePerm D.P ∪ inputs D.truePerm D.Q (D.i₀,D.x)) = _
  rw [y,← show _ = dead D.period D.marked from slice_dead D.C D.w D.marked,
    ← show _ = inputs D.period D.marked D.x from slice_arc D.C D.w (mem_insert_self D.x D.A)]
  ext x
  simp [P,pins,truePerm,C₀,i₀,marked]

theorem unread_eq (b : D.B = univ) :
    D.unseen = Parts.space D.period D.marked \ inputs D.period D.marked D.x := by
  rw [unseen,D.slice_read b]
  ext x
  simp [Parts.space]

theorem spatial_sum (U : Finset (I × X)) (f : X → ℝ) :
    ∑ z ∈ U, D.loadRow f z = ∑ x ∈ slice D.i₀ U, f x := by
  let T := U.filter fun z => z.1 = D.i₀
  have e : T = face D.i₀ (slice D.i₀ U) := by
    ext ⟨i,x⟩
    by_cases d : i = D.i₀ <;> simp [T,d]
  change ∑ z ∈ U, (if z.1 = D.i₀ then f z.2 else 0) = _
  rw [← sum_filter]
  change ∑ z ∈ T, f z.2 = _
  rw [e,face,sum_image]
  exact fun _ _ _ _ h => (Prod.mk.inj h).2

theorem arc_sum (h : x ∈ D.marked) (f : X → ℝ) :
    tailFlow D.truePerm D.cut (D.loadRow f) (D.i₀,x) =
    ∑ z ∈ inputs D.period D.marked x, f z := by
  have d : (D.i₀,x) ∈ D.P := (in_face ..).mpr ⟨rfl,h⟩
  have a : lag D.truePerm D.cut (D.i₀,x) = lag D.truePerm D.P (D.i₀,x) := Parts.add_dead d
  rw [tailFlow,a,← tailFlow,Parts.flow _ d,D.spatial_sum]
  exact congrArg (fun U => ∑ z ∈ U, f z) (slice_arc D.C D.w h)

theorem spatial_power (f : X → ℝ) :
    ∑ x ∈ D.marked, (∑ z ∈ inputs D.period D.marked x, f z)^2 ≤
    D.allPower D.cut f D.truePerm := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show D.P ⊆ D.cut from subset_union_left)
    (fun _ _ _ => sq_nonneg _))
  unfold P pins face
  rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
  exact le_of_eq (sum_congr rfl fun x hx => congrArg (·^2) (D.arc_sum hx f).symm)

end Gap.Probe

end PD3
