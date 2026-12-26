module

public import PD3.RemainingFree

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}
namespace GateCharge
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Circuit I X) (p : I → Law Bool)

/-- The current from a forced crossing is a deterministic row charge.
The second term allows an arbitrary row correction. -/
def forced (a : I → ℝ) (U : Finset (I × X)) (v : I → Bool)
    (q : I × X → ℝ) (z : I × X) :=
  if z ∈ U then 0 else
    (if z.1 ∈ exposed C.wiring U then row C.wiring (spatial C a) v z else 0) + q z

omit [Fintype X] in
theorem untouched (a : I → ℝ) (U : Finset (I × X)) (x y : I × X) (hx : x ∈ U) :
    spatial C (off (exposed C.wiring U) a) x y = 0 := by
  by_cases t : (C.edge x.1).Touch x.2
  · have m : x.1 ∈ exposed C.wiring U :=
      (exposed_iff _ _ _).mpr ⟨x,hx,by simp [Circuit.wiring,t]⟩
    simp [spatial,weight,signed,off,m]
  simp [spatial,weight,signed,(not_or.mp t).1,(not_or.mp t).2]

omit [Fintype X] in
theorem residual_row (a : I → ℝ) (U : Finset (I × X)) (v w : I → Bool)
    (q : I × X → ℝ) (z : I × X) :
    let c := freeze C.wiring (exposed C.wiring U) v
    row c (mask U (fun z y => spatial C a z y + q z)) w z =
      row c (spatial C (off (exposed C.wiring U) a)) w z +
      row c (charge (forced C a U v q)) w z := by
  dsimp only [row,mask,charge,forced]
  by_cases hx : z ∈ U
  · simp [hx,untouched C a U _ _ hx]
  obtain ⟨i,x⟩ := z
  by_cases d : i ∈ exposed C.wiring U
  · have t : (freeze C.wiring (exposed C.wiring U) v).perm w (i,x) =
        C.wiring.perm v (i,x) := by
      change C.perm (blend (exposed C.wiring U) v w) (i,x) = C.perm v (i,x)
      simp [Circuit.action,blend,d]
    simp [hx,d,t,weight,spatial,signed,off]
  simp [hx,d,weight,spatial,off]

theorem residual_energy {P U : Finset (I × X)} {v : I → Bool}
    (d : Grounded (freeze C.wiring (exposed C.wiring U) v) p (P ∪ U))
    (h : ∀ i, 0 < (p i).mass false) (a : I → ℝ) (q : I × X → ℝ) :
    let c := freeze C.wiring (exposed C.wiring U) v
    let r := forced C a U v q
    energy c p (P ∪ U) (mask U (fun z y => spatial C a z y + q z)) ≤
      4 * (∑ i, (p i).mass true / (p i).mass false * (off (exposed C.wiring U) a i)^2) +
      4 * (∑ z, r z ^ 2) + 4 * dissipation c p (potential c p (P ∪ U) (charge r)) := by
  let r := forced C a U v q
  have m := energy_sum d (g := mask U (fun z y => spatial C a z y + q z))
    (f := spatial C (off (exposed C.wiring U) a)) (k := charge r)
    (fun w z => residual_row C a U v w q z)
  have b := leave_energy C p d h a
  simp only [mul_assoc,← mul_sum] at b
  have f := square_correct (freeze C.wiring (exposed C.wiring U) v) p
    (potential (freeze C.wiring (exposed C.wiring U) v) p (P ∪ U) (charge r)) (charge r)
  rw [charge_sq] at f
  dsimp only
  unfold energy at m b ⊢
  unfold r at m f
  linarith only [m,b,f]


theorem forced_balance (a : I → ℝ) (U : Finset (I × X)) (v : I → Bool)
    (q : I × X → ℝ) :
    (∑ z, forced C a U v q z) = - totalFlow C.wiring (spatial C a) U v +
      ∑ z ∈ Uᶜ, q z := by
  let F := fun z => row C.wiring (spatial C a) v z
  have e (z : I × X) :
      forced C a U v q z = F z -
        row C.wiring (spatial C (off (exposed C.wiring U) a)) v z -
        (if z ∈ U then F z else 0) + (if z ∈ Uᶜ then q z else 0) := by
    have h := residual_row C a U v v q z
    have t : (freeze C.wiring (exposed C.wiring U) v).perm v = C.wiring.perm v := by
      have r : blend (exposed C.wiring U) v v = v := by funext i; simp [blend]
      simp [freeze,r]
    simp only [row,charge,t,mask] at h
    unfold F row
    by_cases u : z ∈ U <;> simp only [u,mem_compl,↓reduceIte,not_true_eq_false,
      not_false_eq_true] at h ⊢ <;> linarith
  simp only [e,sum_add_distrib,sum_sub_distrib,F,spatial,total_zero,← sum_filter,
    filter_mem_eq_inter,univ_inter,sub_self,zero_sub]
  rfl


end GateCharge


end Current

end PD3
