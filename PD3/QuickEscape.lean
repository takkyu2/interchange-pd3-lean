module

public import PD3.PayCell
public import PD3.GapTest

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap
namespace Wind
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (S : Schedule I X) (p : I → Law Bool)
  {A U : Finset X} {x : X} {M : ℕ} {w : I → Bool}
/-- A large excursion during the first M periods. No new clocks are sampled. -/
def roam (x : X) (U : Finset X) (M : ℕ) (π : X → X) :=
  ∃ i ≤ M, π^[i] x ∉ U

def quick (x : X) (A U : Finset X) (M : ℕ) (w : I → Bool) :=
  x ∉ A ∧ tip S A U x w ∉ pins S A x ∧
  lag (S.circuit.perm w) (stop S A U x) (root S x) + 1 ≤ Fintype.card I * M

theorem quick_roam (e : quick S x A U M w) : roam x U M (S.spatial w) := by
  have a := far S A U x w e.2.1
  have r : (S.circuit.perm w)^[lag (S.circuit.perm w) (stop S A U x) (root S x)+1]
    (root S x) = (S.circuit.first,(tip S A U x w).2) := Prod.ext a.1 rfl
  obtain ⟨i,k,m⟩ := first_phase S w r
  exact ⟨i,le_of_mul_le_mul_left (k.symm.le.trans e.2.2)
    (Fintype.card_pos_iff.mpr ⟨S.circuit.first⟩),m.symm ▸ a.2⟩

theorem quick_of_roam (e : Disjoint (orbitIn univ (S.spatial w) x) A)
    (u : x ∈ U) (f : roam x U M (S.spatial w)) : quick S x A U M w := by
  obtain ⟨i,h,k⟩ := f
  let π := S.circuit.perm w
  let Q := stop S A U x
  let m := lag π Q (root S x) + 1
  have n : 0 < m := Nat.succ_pos _
  have a : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨S.circuit.first⟩
  have t : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; exact k u)
  have g : π^[Fintype.card I*i-1] (π (root S x)) ∈ Q := by
    rw [← iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 0 < Fintype.card I*i by positivity)]
    rw [root,show π = S.circuit.perm w from rfl,S.repeat_period]
    exact mem_union_right _ ((in_face ..).mpr ⟨rfl,mem_compl.mpr k⟩)
  refine ⟨disjoint_left.mp e (self_mem _ (mem_univ _)),?_,?_⟩
  · intro z
    have r := Current.first_arrival (pin_live π (mem_union_left _ (start S A x)))
      (show pins S A x ⊆ Q from subset_union_left)
    change Route.exit π _ _ = Route.arrival π _ (tip S A U x w) at r
    rw [Route.arrival,ite_eq_left z] at r
    have l : IsPeriodicPt π m (root S x) := Option.some.inj (r.symm.trans (lone S w e))
    have v := (l.iterate_mod_apply (Fintype.card I*i)).trans (S.repeat_period w i x)
    have s := Nat.mod_lt (Fintype.card I*i) n
    cases d : Fintype.card I*i % m with
    | zero =>
      rw [d] at v
      exact k ((Prod.mk.inj v).2 ▸ u)
    | succ j =>
      rw [d] at s v
      have y : π^[j] (π (root S x)) ∈ Q := by
        rw [← iterate_succ_apply,Nat.succ_eq_add_one,v]
        exact mem_union_right _ ((in_face ..).mpr ⟨rfl,mem_compl.mpr k⟩)
      exact not_lt.mpr (lag_le y) (Nat.lt_of_succ_lt_succ s)
  apply le_trans _ (Nat.mul_le_mul_left _ h)
  have b := lag_le g
  change m ≤ _
  have : 0 < Fintype.card I*i := by positivity
  unfold m
  omega


theorem quick_bound (A : Finset X) (M : ℕ) (u : x ∈ U) :
    (joint p).prob (fun w => roam x U M (S.spatial w) ∧
      Disjoint (orbitIn univ (S.spatial w) x) A) ≤
    (joint p).E (fun w => ind (quick S x A U M w) *
      (Probe.mk S p A U x w).h (tip S A U x w)) := by
  let F (w : I → Bool) := ind (quick S x A U M w)
  have d := Current.resume_payoff S.circuit.wiring p
    (show pins S A x ⊆ stop S A U x from subset_union_left)
    (start S A x) (root S x) F (by
      intro v w hw
      have e : tip S A U x v = tip S A U x w :=
        Current.seen_tip hw (mem_union_left _ (start S A x))
      have l := seen_lag S (insert x A)
        (show root S x ∈ stop S A U x from mem_union_left _ (start S A x)) hw
      simp only [F,quick,e,l])
  refine le_of_le_of_eq ((joint p).mono ?_) d
  intro w
  change _ ≤ F w * ind (Route.exit (S.circuit.perm w) _ _ = _)
  by_cases h : roam x U M (S.spatial w) ∧ Disjoint (orbitIn univ (S.spatial w) x) A
  · rw [ind_true h,lone S w h.2,ind_true rfl,mul_one]
    exact (ind_true (quick_of_roam S h.2 u h.1)).symm.le
  rw [ind_false h]
  exact mul_nonneg (ind_mem _).1 (ind_mem _).1


end Wind
end Gap

end PD3
