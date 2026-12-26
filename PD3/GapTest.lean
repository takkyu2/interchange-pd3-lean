module

public import PD3.GapFrame
public import PD3.Orbits

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)


theorem lone (w : I → Bool) {x : X} {A : Finset X}
    (e : Disjoint (orbitIn univ (C.spatial w) x) A) :
    Route.exit (C.circuit.perm w) (pins C A x) (root C x) = some (root C x) := by
  have l := pin_live (C.circuit.perm w) (start C A x)
  obtain ⟨⟨i,z⟩,hz,eq⟩ := exit_mem l
  obtain ⟨rfl,b⟩ := (in_face ..).mp hz
  rcases mem_insert.mp b with rfl|b
  · exact eq
  obtain ⟨n,_,hn⟩ := first_phase C w (k := lag _ _ _ + 1)
    (Option.some.inj ((Current.exit_tip l).symm.trans eq))
  exact False.elim (disjoint_left.mp e (mem_filter.mpr ⟨mem_univ z,n,hn⟩) b)

theorem stopped_far (w : I → Bool) {x : X} {A B : Finset X}
    (e : Disjoint (orbitIn univ (C.spatial w) x) A) (hx : x ∈ B)
    (a : B.card < (orbitIn univ (C.spatial w) x).card) :
    tip C A B x w ∉ pins C A x := by
  intro h
  let π := C.circuit.perm w
  let Q := stop C A B x
  let m := lag π Q (root C x) + 1
  have n : 0 < m := Nat.succ_pos _
  have r := Current.first_arrival (pin_live π (mem_union_left _ (start C A x)))
    (show pins C A x ⊆ Q from subset_union_left)
  change Route.exit π _ _ = Route.arrival π _ (tip C A B x w) at r
  rw [Route.arrival,ite_eq_left h] at r
  have g : IsPeriodicPt π m (root C x) := Option.some.inj (r.symm.trans (lone C w e))
  apply not_le.mpr a
  apply card_le_card
  intro y hy
  obtain ⟨j,rfl⟩ := (mem_filter.mp hy).2
  let k := Fintype.card I * j
  have t : π^[k%m] (root C x) = (C.circuit.first, (C.spatial w)^[j] x) :=
    (g.iterate_mod_apply k).trans (C.repeat_period w j x)
  have s := Nat.mod_lt k n
  cases d : k%m with
  | zero =>
    rw [d] at t
    exact (Prod.mk.inj t).2 ▸ hx
  | succ j =>
    by_contra z
    rw [d] at s t
    have l : π^[j] (π (root C x)) ∈ Q := by
      rw [← iterate_succ_apply,Nat.succ_eq_add_one,t]
      exact mem_union_right _ ((in_face ..).mpr ⟨rfl,mem_compl.mpr z⟩)
    have u := lag_le l
    unfold m at s
    omega

def likelihood (A B : Finset X) (x : X) (w : I → Bool) :=
  ind (x ∉ A ∧ tip C A B x w ∉ pins C A x) *
    Current.resumeProb C.circuit.wiring p (pins C A x) (stop C A B x)
      (root C x) (root C x) w

theorem return_bound (A B : Finset X) (x : X) (hx : x ∈ B) :
    (joint p).prob (fun w => B.card < (orbitIn univ (C.spatial w) x).card ∧
      Disjoint (orbitIn univ (C.spatial w) x) A) ≤
      (joint p).E (likelihood C p A B x) := by
  let F (w : I → Bool) := ind (x ∉ A ∧ tip C A B x w ∉ pins C A x)
  have d := Current.resume_payoff C.circuit.wiring p
    (show pins C A x ⊆ stop C A B x from subset_union_left)
    (start C A x) (root C x) F (by
      intro v w hw
      have e : tip C A B x v = tip C A B x w :=
        Current.seen_tip hw (mem_union_left _ (start C A x))
      simp only [F,e])
  refine le_of_le_of_eq ((joint p).mono ?_) d
  intro w
  change _ ≤ F w * ind (Route.exit (C.circuit.perm w) _ _ = _)
  by_cases h : B.card < (orbitIn univ (C.spatial w) x).card ∧
      Disjoint (orbitIn univ (C.spatial w) x) A
  · have m := disjoint_left.mp h.2 (self_mem _ (mem_univ x))
    rw [ind_true h,lone C w h.2,ind_true rfl,mul_one]
    exact (ind_true ⟨m,stopped_far C w h.2 hx h.1⟩).symm.le
  rw [ind_false h]
  exact mul_nonneg (ind_mem _).1 (ind_mem _).1

end Gap

end PD3
