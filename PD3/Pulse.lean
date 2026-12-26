module

public import PD3.Simultaneous

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Contact Gap
namespace Pulse

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (S : Schedule I X) (p : I → Law Bool) (l : List I) (w : I → Bool)
  {x y a b : X} {i : I} {G : Ground X} {d q : ℝ}

def connects (e : Bond X) (x y : X) :=
  (x = e.x ∧ y = e.y) ∨ (x = e.y ∧ y = e.x)

def isolated (x y : X) (i : I) :=
  ∀ j ∈ l, j ≠ i → (S.edge j).Touch x ∨ (S.edge j).Touch y → w j = false

def usable (x y : X) (i : I) := connects (S.edge i) x y ∧ isolated S l w x y i

def flip (w : I → Bool) (i : I) := Function.update w i (!w i)

def pay (w : I → Bool) (i : I) := (p i).mass (!w i)

def flow (x y : X) := ∑ i ∈ l.toFinset, ind (usable S l w x y i) * pay p w i

omit [Fintype I] in
theorem flip_involution (i : I) : Involutive (fun w => flip w i) := by
  intro v
  simp [flip]

theorem balance (i : I) :
    (joint p).mass w * pay p w i = (joint p).mass (flip w i) * pay p (flip w i) i := by
  simpa [pay,flip] using joint_balance p i w (!w i)

omit [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X] in
theorem both : usable S l w x y i ↔ usable S l w y x i := by
  unfold usable connects isolated
  constructor
  · rintro ⟨a,d⟩
    exact ⟨a.elim (fun b => Or.inr b.symm) (fun b => Or.inl b.symm),
      fun j h n k => d j h n k.symm⟩
  rintro ⟨a,d⟩
  exact ⟨a.elim (fun b => Or.inr b.symm) (fun b => Or.inl b.symm),
    fun j h n k => d j h n k.symm⟩

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem again (h : usable S l w x y i) : usable S l (flip w i) y x i := by
  apply (both ..).mpr
  refine ⟨h.1,fun j m n b => ?_⟩
  exact (update_of_ne n ..).trans (h.2 j m n b)

omit [Fintype X] [DecidableEq X] [Fintype I] in
theorem untouched {v : I → Bool}
    (e : ∀ j ∈ l, (S.edge j).Touch x ∨ (S.edge j).Touch y → w j = v j) :
    flow S p l w x y = flow S p l v x y := by
  apply sum_congr rfl
  intro k hk
  have m := List.mem_toFinset.mp hk
  by_cases a : connects (S.edge k) x y
  · have d := e k m (Or.inl (a.imp And.left And.left))
    have z : isolated S l w x y k ↔ isolated S l v x y k :=
      ⟨fun t j h n b => (e j h b).symm.trans (t j h n b),
       fun t j h n b => (e j h b).trans (t j h n b)⟩
    simp only [usable,z,pay,d]
  simp [usable,a]

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem fixed : Probe.FixedBy l.toFinset (flow S p l) := by
  intro u v b
  funext x y
  exact untouched S p l u (fun i hi _ => b i (List.mem_toFinset.mpr hi))

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem nearby (h : usable S l w x y i) :
    localChange (flow S p l w) (flow S p l (flip w i)) x y := by
  intro a b ax ay bx by'
  apply untouched
  intro j _ t
  have e : j ≠ i := by
    rintro rfl
    rcases h.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [Bond.Touch,ax,ay,bx,by'] at t
  exact (update_of_ne e ..).symm

omit [Fintype I] [DecidableEq X] [Fintype X] in
theorem flow_positive (x y : X) : 0 ≤ flow S p l w x y :=
  sum_nonneg fun i _ => mul_nonneg (ind_mem _).1 ((p i).nonneg _)

omit [Fintype I] [DecidableEq X] [Fintype X] in
theorem flow_symm (x y : X) : flow S p l w x y = flow S p l w y x :=
  sum_congr rfl fun i _ => by rw [both S l w (x := x)]

omit [DecidableEq X] in
theorem one (e : Bond X) (x : X) :
    ∑ y, ind (connects e x y) = ind (e.Touch x) := by
  by_cases h : x = e.x
  · simp [h,connects,Bond.Touch,e.ne,ind]
  by_cases k : x = e.y
  · simp [k,connects,Bond.Touch,e.ne.symm,ind]
  simp [connects,Bond.Touch,h,k]

end Pulse

end PD3
