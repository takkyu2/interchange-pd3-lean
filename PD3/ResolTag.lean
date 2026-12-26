module

public import PD3.ResolDoor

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

def originSite (x : X) (Y : Finset (I × X)) :=
  if t : Y.Nonempty then (Classical.choose t).2 else x

def compactLoop (G : Ground X) (r : ℕ) (Y : Finset (I × X)) :=
  ∀ z ∈ Y, ∀ w ∈ Y, G.dist z.2 w.2 ≤ 2*r

def tagged (G : Ground X) (h : I → Bool) (r : ℕ) (f : I → ℝ) (φ : X → ℝ)
    (Y : Finset (I × X)) (z : I × X) :=
  if D.doorway h Y ∨ ¬compactLoop G r Y then 0 else
    row D.C₀.wiring (GateCharge.spatial D.C₀ f) D.w z *
      (φ (D.C.edge z.1).x - φ (originSite D.x Y))

def tagRow (G : Ground X) (h : I → Bool) (r : ℕ) (f : I → ℝ) (φ : X → ℝ) (z : I × X) :=
  if e : z ∈ D.unmarked then
    D.tagged G h r f φ (Classical.choose (one_cycle e).exists) z
  else 0

def tagSite (G : Ground X) (h : I → Bool) (r : ℕ) (f : I → ℝ) (φ : X → ℝ) :=
  D.rootSum h (D.tagRow G h r f φ)

theorem tag_at (G : Ground X) (h : I → Bool) (r : ℕ) (f : I → ℝ) (φ : X → ℝ)
    {Y : Finset (I × X)} (m : Y ∈ D.loopsAt D.w) {z : I × X} (e : z ∈ Y) :
    D.tagRow G h r f φ z = D.tagged G h r f φ Y z := by
  have t := (internal_iff.mp m).1 e
  rw [tagRow,dite_eq_left t]
  rw [(one_cycle t).unique (Classical.choose_spec (one_cycle t).exists) ⟨m,e⟩]

theorem tag_free (G : Ground X) (h : I → Bool) (r : ℕ) (f : I → ℝ) (φ : X → ℝ)
    {z : I × X} (e : z ∉ D.unmarked) :
    D.tagRow G h r f φ z = 0 := dite_eq_right e

variable {D} {Y : Finset (I × X)} {z : I × X} {a : X} {o u : Environment I}
    {f : I → ℝ} {T : ℕ} {good : (I → Bool) → Prop}

namespace Window
variable (v : D.Window G l h K low)
include v
theorem tag_inactive (G' : Ground X) (r : ℕ) (f : I → ℝ) (φ : X → ℝ)
    (j : z ∉ D.events h) : D.tagRow G' h r f φ z = 0 := by
  have t : row D.C₀.wiring (GateCharge.spatial D.C₀ f) D.w z = 0 :=
    by_contra fun k => j (mem_union_right _ ((D.in_slit ..).mpr
      ⟨mem_univ _,v.actual_port z k⟩))
  simp [tagRow,tagged,t]

variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
  (a₀ : D.Layout C B J j R r q l s) (b : D.Sectioned G N f)
  (st : reversible h good D.w)
include a₀ b st
theorem tag_loop (φ : X → ℝ) (m : Y ∈ D.loopsAt D.w) :
    (∑ z ∈ Y, D.tagRow G h r f φ z) =
      (1 - selected D.C₀.wiring D.p D.P good (D.unmarked \ Y) D.w) *
        totalFlow D.C₀.wiring (D.test f φ) Y D.w := by
  rw [sum_congr rfl (fun z e => D.tag_at G h r f φ m e)]
  by_cases u : D.doorway h Y
  · simp [tagged,u,selected,ind_true (v.door_accept m st u)]
  have n := mt (v.accept_door (good := good) m) u
  have t : compactLoop G r Y := fun _ e _ c => v.omitted_local a₀ st.intact.2 m n e c
  have l := v.zero_cycle a₀ b st.intact.2 m n
  simp only [tagged,u,t,not_true_eq_false,or_self,ite_false,selected,ind_false n,
    sub_zero,one_mul,mul_sub,sum_sub_distrib,← sum_mul]
  unfold totalFlow at l ⊢
  rw [l,zero_mul,sub_zero]
  exact sum_congr rfl fun _ _ => (D.test_row f φ _ _).symm


theorem tag_total (φ : X → ℝ) :
    (∑ x, D.tagSite G h r f φ x) =
      excluded D.C₀.wiring D.p D.P good (D.test f φ) D.w := by
  let F := D.tagRow G h r f φ
  have u : (∑ z ∈ D.events h, F z) = ∑ z, F z :=
    sum_subset (subset_univ _) (fun _ _ j => v.tag_inactive G r f φ j)
  have w : (∑ z ∈ D.unmarked, F z) = ∑ z, F z :=
    sum_subset (subset_univ _) (fun _ _ j => D.tag_free G h r f φ j)
  rw [tagSite,D.rootSum_total]
  apply (u.trans w.symm).trans
  rw [unmarked,← internal_sum]
  exact sum_congr rfl fun Y m => v.tag_loop a₀ b st φ m


end Window
end Probe
end Gap

end PD3
