module

public import PD3.ScreenClear

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {π τ : Equiv.Perm S} {P U A : Finset S} {x y : S}

theorem tail_screen {x : S} (d : A ⊆ P) {g f : S → ℝ} (e : ∀ z ∉ screen π P A, f z = g z)
    (a : Live π P x) (k : x ∉ screen π P A) :
    tailFlow π (P ∪ screen π P A) f x = tailFlow π P g x := by
  by_cases q : π x ∈ P
  · rw [tail_pin (mem_union_left _ q),tail_pin q,e x k]
  have n := mt (screen_next_iff d q).mp k
  have b : Live π (P ∪ screen π P A) x := ⟨_,mem_union_left _ a.mem⟩
  rw [tail_next b (by simp [n,q]),tail_next a q,e x k,
    tail_screen d e ((live_forward q).mpr a) n]
termination_by lag π P x
decreasing_by rw [lag_succ a q]; omega

def otherArcs (π : Equiv.Perm S) (P A : Finset S) (g : S → S → ℝ) :=
  ∑ z ∈ P \ A, tailFlow π P (fun y => g y (π y)) z ^ 2

theorem screen_cost (π : Equiv.Perm S) (d : A ⊆ P) (g : S → S → ℝ) :
    arcSum π (P ∪ screen π P A) (mask (screen π P A) g) = otherArcs π P A g := by
  let U := screen π P A
  have t : P ∪ U = (P \ A) ∪ U := by
    rw [← screen_root (π := π) d]
    ext z
    simp only [Finset.mem_sdiff,mem_union,mem_inter,U]
    tauto
  have r : Disjoint (P \ A) U := by
    refine disjoint_left.mpr fun z h m => (mem_sdiff.mp h).2 ?_
    rw [← screen_root (π := π) d]
    exact mem_inter.mpr ⟨(mem_sdiff.mp h).1,m⟩
  have v (z) (hz : z ∈ U) :
      tailFlow π (P ∪ U) (fun y => mask U g y (π y)) z ^ 2 = 0 := by
    rw [tail_pin (screen_next d hz)]
    simp [mask,hz]
  unfold arcSum otherArcs
  refine (sum_congr t (fun _ _ => rfl)).trans ?_
  rw [sum_union r,sum_eq_zero v,add_zero]
  refine sum_congr rfl fun z hz => congrArg (· ^ 2) ?_
  exact tail_screen d (fun _ h => ite_eq_right h) (pin_live _ (mem_sdiff.mp hz).1)
    (disjoint_left.mp r hz)

end Current

end PD3
