module

public import PD3.ResolEarly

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

def doorway (h : I → Bool) (Y : Finset (I × X)) :=
  ∃ i, h i = true ∧
    (((i,(D.C.edge i).x) ∈ Y ∧ (i,(D.C.edge i).y) ∉ D.unmarked) ∨
     ((i,(D.C.edge i).y) ∈ Y ∧ (i,(D.C.edge i).x) ∉ D.unmarked))

def reversible (h : I → Bool) (good : (I → Bool) → Prop) (w : I → Bool) :=
  good w ∧ ∀ i, h i = true → ∀ b, good (update w i b)

variable {D} {Y : Finset (I × X)} {good : (I → Bool) → Prop}
    {i : I} {z y : I × X}

omit [Fintype I] [Fintype X] in
theorem exit_of_failure {π : Equiv.Perm (I × X)} (b : ¬ Current.Closed π Y) :
    ∃ z ∈ Y, π z ∉ Y := by
  by_contra! k
  have t := eq_of_subset_of_card_le (image_subset_iff.mpr k)
    (card_image_of_injective _ π.injective).ge
  apply b
  intro z
  refine ⟨fun a => ?_,k z⟩
  rw [← t] at a
  obtain ⟨u,v,d⟩ := mem_image.mp a
  exact π.injective d ▸ v

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem reversible.intact {w : I → Bool} (m : reversible h good w) : intact h good w :=
  ⟨m.1,fun i b => m.2 i b true⟩

namespace Window
variable (v : D.Window G l h K low)
include v

omit [Fintype X] [DecidableEq X] in
theorem both_mass (e : h i = true) (b : Bool) :
    0 < (joint D.p).mass (update D.w i b) := by
  have c : 0 < (D.p i).mass b := by
    rw [v.rates]
    exact v.positive.trans_le (Flags.both v.positive v.half e b)
  have d := mul_pos v.active c
  rw [joint_balance] at d
  exact pos_of_mul_pos_left d ((D.p i).nonneg _)

variable (cyc : Y ∈ D.loopsAt D.w) (s : reversible h good D.w)
include cyc s

theorem return_at {x u : I × X} (a : Switch D.C₀.perm i z y x u)
    (e : h i = true) (j : z ∈ Y) (k : y ∉ D.unmarked) :
    Accept D.C₀.wiring D.p D.P good (D.unmarked \ Y) D.w := by
  have f := a.flip D.w
  cases l : D.w i with
  | false =>
    rw [show update D.w i false = D.w by rw [← l,update_eq_self]] at f
    exact return_cycle (c := D.C₀.wiring) f cyc j k (v.both_mass e _) (s.2 i e _)
  | true =>
    rw [show update D.w i true = D.w by rw [← l,update_eq_self]] at f
    exact return_cycle (c := D.C₀.wiring) f.symm cyc j k (v.both_mass e _) (s.2 i e _)

theorem door_accept (e : D.doorway h Y) :
    Accept D.C₀.wiring D.p D.P good (D.unmarked \ Y) D.w := by
  obtain ⟨i,g,j⟩ := e
  rcases j with ⟨x,y⟩|⟨x,y⟩
  · exact v.return_at cyc s (D.C₀.switch i) g x y
  exact v.return_at cyc s (D.C₀.switch i).comm g x y


omit s in
theorem accept_door (a : Accept D.C₀.wiring D.p D.P good (D.unmarked \ Y) D.w) :
    D.doorway h Y := by
  obtain ⟨w,d,_,e,b⟩ := a
  obtain ⟨r,t₀,t₁,_⟩ := internal_iff.mp cyc
  have l : ¬Current.Closed (D.C₀.perm w) Y := by
    intro j
    obtain ⟨z,hz⟩ := t₁
    have i := j.sub_dead (disjoint_of_subset_right r (dead_disjoint ..)) hz
    change z ∈ dead (D.C₀.wiring.perm w) D.P at i
    rw [e] at i
    exact (mem_sdiff.mp i).2 hz
  obtain ⟨⟨i,x⟩,u,y⟩ := exit_of_failure l
  have c : (D.C₀.edge i).Touch x := by
    by_contra j
    have eq : D.C₀.perm w (i,x) = D.C₀.perm D.w (i,x) := by
      rw [D.C₀.fixed _ _ _ j,D.C₀.fixed _ _ _ j]
    exact y (eq.symm ▸ (t₀ _).mpr u)
  have neq : w i ≠ D.w i := by
    intro j
    have eq : D.C₀.perm w (i,x) = D.C₀.perm D.w (i,x) := by simp [Circuit.action,j]
    exact y (eq.symm ▸ (t₀ _).mpr u)
  have q : h i = true := by
    have p := v.active
    unfold Active at p
    rw [v.rates] at d p
    cases c : w i with
    | true => exact Flags.status d c
    | false => exact Flags.status p (by exact Bool.eq_true_of_not_eq_false (fun j => neq (c.trans j.symm)))
  have out (z) (k : D.C₀.perm w (i,x) = D.C₀.perm D.w z) : z ∉ D.unmarked := by
    intro l
    have g : z ∉ Y := fun p => y (k.symm ▸ (t₀ _).mpr p)
    have a := congrArg (fun c : Wiring (I × X) I => c.perm w z) b
    change D.C₀.wiring.perm (blend _ w w) z = D.C₀.wiring.perm (blend _ D.w w) z at a
    have k₀ : z ∈ D.unmarked \ Y := mem_sdiff.mpr ⟨l,g⟩
    rw [fixed_row _ k₀,fixed_row _ k₀] at a
    exact g ((D.C₀.perm w).injective (k.trans a.symm) ▸ u)
  refine ⟨i,q,?_⟩
  rw [show D.C.edge i = D.C₀.edge i from rfl]
  rcases c with rfl|rfl
  · refine Or.inl ⟨u,out _ ?_⟩
    rw [(D.C₀.switch i).fst,(D.C₀.switch i).snd]
    cases a : w i <;> cases j : D.w i <;> first | rfl | exact (neq (a.trans j.symm)).elim
  refine Or.inr ⟨u,out _ ?_⟩
  rw [(D.C₀.switch i).snd,(D.C₀.switch i).fst]
  cases a : w i <;> cases j : D.w i <;> first | rfl | exact (neq (a.trans j.symm)).elim

theorem accept_iff_door :
    Accept D.C₀.wiring D.p D.P good (D.unmarked \ Y) D.w ↔ D.doorway h Y :=
  ⟨v.accept_door cyc,v.door_accept cyc s⟩


end Window
end Probe
end Gap

end PD3
