module

public import PD3.MatchDebit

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

def column (o : draw n s m) (c : Cube R) (a : Point 3 n × Button s m × Bool) :=
  address (o,a.1) ((c,a.2.1),a.2.2)

theorem column_inj (o : draw n s m) (c : Cube R) :
    Injective (column o c) := by
  rintro ⟨y,j,b⟩ ⟨z,k,r⟩ e
  have q : (address (o,y) ((c,j),b)).1 = (address (o,z) ((c,k),r)).1 := congrArg Prod.fst e
  rw [address_gate,address_gate,indexAt,indexAt] at q
  obtain ⟨h,w⟩ := pin_eq q
  have p : y = z := (at_bij n _).1 h
  change j = k at w
  subst z k
  let a := mark ((c,j),b)
  have f : place (o,y) (a.pos b) = place (o,y) (a.pos r) := congrArg Prod.snd e
  have n₀ : place (o,y) (a.pos false) ≠ place (o,y) (a.pos true) := by
    rw [← a.on_left,← a.on_right]
    exact Bond.ne _
  cases b <;> cases r <;> first | rfl | exact (n₀ f).elim | exact (n₀ f.symm).elim

theorem sum_inject {X Y : Type} [Fintype X] [Fintype Y] {d : X → Y}
    (h : Injective d) {g : Y → ℝ} (a : ∀ y, 0 ≤ g y) :
    ∑ x, g (d x) ≤ ∑ y, g y :=
  sum_le_sum_of_injOn d h.injOn (subset_univ _) (fun _ _ => le_rfl) (fun y _ _ => a y)

def volume (R : ℕ) : ℝ := Fintype.card (Cube R)

def outlay (A : Setup) (α : Fin 3) (o : draw n s m) :=
  sumW (table n s m) o.2.1 2 + (sample A o).bareWork (electric A α o)

theorem tally_sum (A : Setup) (α : Fin 3) (o : draw n s m) (R : ℕ) :
    (∑ y, ∑ j : Label R s m, tally A α j (o,y)) ≤ volume R * outlay A α o := by
  have h (c : Cube R) :
      (∑ a, vertexCost A α o (column o c a)) ≤ outlay A α o :=
    (sum_inject (column_inj o c) (vertex_nonneg A α o)).trans (vertex_sum ..)
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]
  have g := sum_le_sum (s := univ) (fun c _ => h c)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.sum_prod_type] at g
  exact g

theorem volume_eq (R : ℕ) : volume R = (2*(R:ℝ)+1)^3 := by
  simp [volume,Cube]

theorem volume_pos (R : ℕ) : 0 < volume R := by rw [volume_eq]; positivity

abbrev prize (A : Setup) (l : List (Indices 3 n s m)) (i : Fin 3) :=
  payoff A.B A.r A.k A.p (ceilingW n) l i

theorem prize_nn (a : Ready A l) (i : Fin 3) (o : draw n s m) :
    0 ≤ prize A l i o := by
  obtain ⟨_,_,_,_,_,_,_,hs,hp,_⟩ := a
  exact payoff_nn _ _ _ hs hp (by unfold ceilingW; positivity) ..

theorem outlay_le (a : Ready A l) (h : Pool.usable A l o) (α : Fin 3) :
    outlay A α o ≤ 5 * prize A l α o := by
  have t : sumW (table n s m) o.2.1 2 ≤ prize A l α o := by
    obtain ⟨_,_,_,_,_,_,_,hs,hp,_⟩ := a
    unfold prize payoff
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (by unfold sumW; positivity) (by norm_num)) (mul_nonneg (by norm_num)
        (effort_nn _ _ _ _ _ _ _ (by positivity) (by unfold ceilingW; positivity) hp ..))
  have d := work_pay a h α
  unfold prize at t ⊢
  unfold outlay
  linarith only [t,d]

def charges (A : Setup) (α : Fin 3) (R : ℕ) (x : Root n s m) :=
  ∑ j : Label R s m, tally A α j x

theorem charges_nn (A : Setup) (α : Fin 3) (R : ℕ) (x : Root n s m) :
    0 ≤ charges A α R x := sum_nonneg fun _ _ => tally_nonneg ..

theorem charges_le (a : Ready A l) (h : Pool.usable A l o) (α : Fin 3) (R : ℕ) :
    (∑ y, charges A α R (o,y)) ≤ volume R * (5*prize A l α o) :=
  (tally_sum A α o R).trans
    (mul_le_mul_of_nonneg_left (outlay_le a h α) (volume_pos _).le)

end Panel
end Gap.Sync

end PD3
