module

public import PD3.MatchLedger

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

def item (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (ω : Ω) (x : Root n s m)
    (z y : Vertex n s m) :=
  Harmonic.debit (around R x.2 z) (around R x.2 y) (moving z y)
    (P.render α ω x z) (P.render α ω x y)

def due (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (ω : Ω) (x : Root n s m)
    (z : Vertex n s m) :=
  let T := sample P.setup x.1
  (T.p z.1).E fun b => P.item α R ω x z (branch T b z)

theorem due_sum (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (ω : Ω) (x : Root n s m) :
    let T := sample P.setup x.1
    Harmonic.expense T.bare T.p moving (around R x.2) (P.render α ω x) =
      ∑ z, P.due α R ω x z := by
  exact sum_congr rfl fun z _ => one_bit _ z (P.item α R ω x z)

theorem Uses.visit (u : P.Uses D (R+3) ω l x) (a : 0 < R) (α : Fin 3)
    (z : Vertex n s m) (g : 0 < P.due α R ω x z) :
    (tor n).dist x.2 z.2 ≤ R+1 := by
  let T := sample P.setup x.1
  by_contra m₀
  refine (not_le.mpr g) ?_
  unfold due
  dsimp only
  refine le_trans ((T.p z.1).mono (g := fun _ => 0) fun b => ?_) (Law.const ..).le
  have v := u.size
  have t : (tor n).dist z.2 (branch T b z).2 ≤ 1 :=
    (Harmonic.motion (by unfold side at v; omega : 3 ≤ n)
      (blend T.locked T.w (fun _ => b)) z 0).1
  have e : ¬Harmonic.closeBy (around R x.2 z) (around R x.2 (branch T b z)) := by
    rintro (q|q)
    · exact m₀ ((Harmonic.location_close a q).trans (Nat.le_succ _))
    exact m₀ ((world n).triangle (Harmonic.location_close a q)
      (by rw [(world n).symm]; exact t))
  exact (ite_eq_right e).le

theorem Uses.active (u : P.Uses D (R+3) ω l x) (h : Close (R+1) 0 z) (α : Fin 3)
    (g : 0 < P.due α R ω x (i,place x z)) : touchAt x z i = true := by
  let T := sample P.setup x.1
  by_contra e
  refine (not_le.mpr g) ?_
  refine le_trans ((T.p i).mono_on (g := fun _ => 0) fun b w => ?_) (Law.const ..).le
  have q := branch_idle T u.2.1.1.2 rfl (mt contact_iff.mpr e) b w
  have c := u.quiet_render (h.mono (by omega)) α e b w
  simp only [item,Harmonic.debit,c,sub_self,ne_eq,moving]
  simp [q,T]

theorem Uses.label (u : P.Uses D (R+3) ω l x) (a : 0 < R)
    (α : Fin 3) (y : Vertex n s m) (w : 0 < P.due α R ω x y) :
    ∃ j : Label (R+2) s m, address x j = y ∧ (mark j).bit x = true := by
  obtain ⟨i,v⟩ := y
  have c := (offset_bound x.2 v).mono (u.visit a α (i,v) w)
  have d := u.active c α (i := i) (by rwa [place_offset])
  obtain ⟨k,r,rfl,e,h⟩ := Key.from_touch d
  obtain ⟨j,t,b⟩ := label_of k (k.around (r := r) (e ▸ c) false) r
  refine ⟨j,?_,t.symm ▸ h⟩
  rw [address,t,b,Key.start,← e,place_offset]

theorem Uses.due_le (u : P.Uses D (R+3) ω l x) (g : P.Bounded) (p : 0 < P.prob.mass ω)
    (α : Fin 3) (j : Label (R+2) s m) (v : (mark j).bit x = true) :
    P.due α R ω x (address x j) ≤ tally P.setup α j x + 4*P.budget α j ω := by
  let a := mark j
  let μ := Law.coin P.setup.p
  let T := sample P.setup x.1
  have h : a.inside (R+3) := mark_inside j
  have d := u.mix_cost g p α j h v
  change (T.p (a.idAt x)).E (fun b =>
    P.item α R ω x (a.start x j.2) (a.finish P.setup x j.2 b)) ≤ _
  rw [show T.p (a.idAt x) = _ from a.rate P.setup v]
  refine le_trans (b := μ.E (fun b => 1 + (P.mix (P.changeAt α a j.2 b) ω)^2)) ?_ ?_
  · refine μ.mono fun b => ?_
    rw [item,Harmonic.debit,u.change_render h v]
    split
    · exact add_le_add_left (ind_mem _).2 _
    exact add_nonneg zero_le_one (sq_nonneg _)
  rw [Law.add,Law.const]
  refine add_le_add ?_ d
  rw [tally,address,vertex_hit _ _ _ v]
  exact le_add_of_nonneg_right (Law.nonneg_E _ fun b => sq_nonneg _)

theorem Uses.expense_le (u : P.Uses D (R+3) ω l x) (g : P.Bounded)
    (p : 0 < P.prob.mass ω) (a : 0 < R) (α : Fin 3) :
    let T := sample P.setup x.1
    Harmonic.expense T.bare T.p moving (around R x.2) (P.render α ω x) ≤
      ∑ j : Label (R+2) s m, (tally P.setup α j x + 4*P.budget α j ω) := by
  dsimp only
  rw [due_sum]
  refine cover_sum (address x) (fun j => add_nonneg (tally_nonneg ..)
    (mul_nonneg (by norm_num) (budget_nonneg ..))) ?_
  intro y w
  obtain ⟨j,rfl,v⟩ := u.label a α y w
  exact ⟨j,rfl,u.due_le g p α j v⟩

end Panel
end Gap.Sync

end PD3
