module

public import PD3.MatchFollow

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

variable {D : Depth}

def Room (D : Depth) (R H n t : ℕ) :=
  D.span R ≤ H ∧ D.step+1 ≤ H ∧ 2*H < side n ∧ 2*H < side t

theorem Room.symm (a : Room D R H n t) : Room D R H t n :=
  ⟨a.1,a.2.1,a.2.2.2,a.2.2.1⟩

theorem legs (g : Regular x) (f : Regular y) (e : See H x y)
    (b : 2*K+1 < side n) (l : Close R 0 z) (r : R+M*K+1 ≤ H)
    (h : LoopLocal M K (moveRoot z x)) (j : ℕ) (j₀ : j ≤ M) :
    ∃ v, Close (j*K) z v ∧ (cycleOf x.1)^[j] (place x z) = place x v ∧
      (cycleOf y.1)^[j] (place y z) = place y v := by
  induction j with
  | zero => exact ⟨z,Close.refl _ _,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨u,p,u₁,u₂⟩ := ih (by omega)
    have hk : R+j*K+K+1 ≤ H := by
      have w := Nat.mul_le_mul_right K j₀
      rw [Nat.succ_mul] at w
      omega
    have l₀ : Local K (moveRoot u x) := by
      have w : advance j (moveRoot z x) = moveRoot u x :=
        Prod.ext rfl u₁
      rw [← w]
      exact h j j₀
    obtain ⟨v,q,v₁,v₂⟩ := pair_forward g f e b (l.tri p) hk l₀
    rw [Nat.succ_mul,iterate_succ_apply',iterate_succ_apply']
    exact ⟨v,p.tri q,by rw [u₁];exact v₁,by rw [u₂];exact v₂⟩

theorem loop_agree (g : Regular x) (f : Regular y) (e : See H x y)
    (b : 2*K+1 < side n) (b₁ : H < side n) (b₂ : H < side t)
    (l : Close R 0 z) (r : R+M*K+1 ≤ H) (h : LoopLocal M K (moveRoot z x)) :
    place x z ∈ CurrentBand.clipped (cycleOf x.1) M ↔
    place y z ∈ CurrentBand.clipped (cycleOf y.1) M := by
  rw [CurrentBand.clip_short,CurrentBand.clip_short]
  apply not_congr
  unfold Long
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  obtain ⟨v,q,v₁,v₂⟩ := legs g f e b l r h (i+1) hi
  have w : (i+1)*K ≤ M*K := Nat.mul_le_mul_right K hi
  rw [v₁,v₂]
  apply not_congr
  constructor
  · intro u
    have k := at_inj x.2 q.symm (by omega) u
    rw [k]
  intro u
  have k := at_inj y.2 q.symm (by omega) u
  rw [k]

theorem phase_zero (g : Regular x) (f : Regular y) (e : See H x y)
    (u : Room D R H n t) (a : Clear D R x) (b : Clear D R y) (l : Close (R+D.back) 0 z) :
    place x z ∈ asleep x.1 ↔ place y z ∈ asleep y.1 := by
  obtain ⟨p,q,h,k⟩ := u
  unfold Depth.span at p
  exact (a.2.2.1 z l).trans ((loop_agree g f e (by omega) (by omega) (by omega)
    l (by omega) (a.2.2.2 z l)).trans (b.2.2.1 z l).symm)

def off (x : Root n s m) (L : List (Tick s m)) (z : Vec) :=
  follow x L.reverse (place x z) ∈ asleep x.1

theorem off_agree (g : Regular x) (f : Regular y) (e : See H x y)
    (u : Room D R H n t) (a : Clear D R x) (b : Clear D R y) (l : Close R 0 z)
    (L : List (Tick s m)) (h : L.Sublist (ticks s m)) :
    off x L z ↔ off y L z := by
  have w := u.1
  have k := u.2.2.1
  unfold Depth.span at w
  obtain ⟨v,q,v₁,v₂⟩ := pair_back g f e (by omega) l (by omega) (a.2.1 z l) L h
  unfold off
  rw [← v₁,← v₂,follow_reverse g,follow_reverse f]
  unfold follow
  rw [move_back,move_back]
  exact phase_zero g f e u a b (l.tri q)

end Gap.Sync

end PD3
