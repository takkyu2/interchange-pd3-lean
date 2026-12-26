module

public import PD3.MatchLamps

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

def frame (x : Root n s m) (a : Tick s m) (v : Point 3 n) :=
  move (table n s m) x.1.2.2 (row n a) v

theorem flag_move (g : Regular x) (l : List (Indices 3 n s m)) (v : Point 3 n) :
    move (table n s m) x.1.2.2 (l.filter x.1.2.1) v =
      move (table n s m) x.1.2.2 l v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [List.filter_cons]
    split
    · rw [move_cons,move_cons,ih]
    rename_i k
    have c := mt (g.2 i) k
    rw [move_cons,Circuit.action,ite_eq_right c]
    exact ih v

theorem row_flag (g : Regular x) (b : tick i = a) (f : x.1.2.1 i = true) :
    (row n a).filter x.1.2.1 = [i] := by
  have y : i ∈ (row n a).filter x.1.2.1 := List.mem_filter.mpr ⟨(row_mem _ _).mpr b,f⟩
  have v := g.1.single a
  generalize (row n a).filter x.1.2.1 = l at *
  match l with
  | [] => simp at y
  | [k] => rw [List.mem_singleton] at y; rw [y]
  | _ :: _ :: _ => simp at v

theorem frame_action (g : Regular x) (b : tick i = a) (f : x.1.2.1 i = true)
    (v : Point 3 n) :
    frame x a v = (table n s m).circuit.action x.1.2.2 i v := by
  rw [frame,← flag_move g,row_flag g b f]
  rfl

theorem frame_inverse (g : Regular x) (a : Tick s m) (v : Point 3 n) :
    frame x a v = move (table n s m) x.1.2.2 (row n a).reverse v := by
  rw [frame,← flag_move g,← flag_move g (row n a).reverse,List.filter_reverse,
    Rewind.small_reverse _ (g.1.single a)]

theorem frame_idle (x : Root n s m) (a : Tick s m) (v : Point 3 n)
    (h : ∀ i, tick i = a → ((table n s m).edge i).Touch v → x.1.2.2 i ≠ true) :
    frame x a v = v := by
  have p (l : List (Indices 3 n s m)) (u : ∀ i ∈ l, tick i = a) :
      move (table n s m) x.1.2.2 l v = v := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have f : (table n s m).circuit.action x.1.2.2 i v = v := by
        rw [Circuit.action]
        split
        · rename_i bit
          have r := not_or.mp (show ¬((table n s m).edge i).Touch v from fun w =>
            h i (u i (by simp)) w bit)
          exact Equiv.swap_apply_of_ne_of_ne r.1 r.2
        rfl
      rw [move_cons,f]
      exact ih (fun _ t => u _ (List.mem_cons_of_mem _ t))
  exact p _ (fun i b => (row_mem _ _).mp b)

theorem frame_fire (g : Regular x) (b : x.1.2.2 (gate x a u d) = true)
    (h : z = u ∨ z = stride d 1 + u) :
    ∃ v, Close 1 z v ∧ frame x a (place x z) = place x v ∧
      ∀ {t : ℕ} (y : Root t s m), Regular y → y.1.2.2 (gate y a u d) = true →
        frame y a (place y z) = place y v := by
  have act {l : ℕ} (y : Root l s m) (e : Regular y) (k : y.1.2.2 (gate y a u d) = true) :
      frame y a (place y z) =
        Equiv.swap (place y u) (place y (stride d 1 + u)) (place y z) := by
    rw [frame_action e (gate_tick _ _ _ _) (e.2 _ k),Circuit.action,ite_eq_left k,← gate_right y a u d]
    rfl
  rcases h with j | j <;> subst z
  · exact ⟨_,step_close u d,by rw [act x g b,Equiv.swap_apply_left],fun y e k =>
      by rw [act y e k,Equiv.swap_apply_left]⟩
  exact ⟨_,(step_close u d).symm,by rw [act x g b,Equiv.swap_apply_right],fun y e k =>
    by rw [act y e k,Equiv.swap_apply_right]⟩

theorem frame_pair (g : Regular x) (f : Regular y) (e : See H x y) (a : Tick s m)
    (l : Close R 0 z) (m₀ : R+1 ≤ H) :
    ∃ v, Close 1 z v ∧ frame x a (place x z) = place x v ∧ frame y a (place y z) = place y v := by
  by_cases h : ∃ u d, Close 1 z u ∧ (z = u ∨ z = stride d 1 + u) ∧
      x.1.2.2 (gate x a u d) = true
  · obtain ⟨u,d,p,q,b⟩ := h
    obtain ⟨v,k,r,w⟩ := frame_fire g b q
    exact ⟨v,k,r,w y f (((e.one (l.extend p m₀) a d).2).symm.trans b)⟩
  refine ⟨z,Close.refl 1 z,frame_idle x a _ ?_,frame_idle y a _ ?_⟩
  · intro i j k b
    obtain ⟨u,d,p,q,r⟩ := gate_incidence x z i k
    rw [j] at r
    exact h ⟨u,d,p,q,by rw [r,b]⟩
  intro i j k b
  obtain ⟨u,d,p,q,r⟩ := gate_incidence y z i k
  rw [j] at r
  exact h ⟨u,d,p,q,by rw [(e.one (l.extend p m₀) a d).2,r,b]⟩

end Gap.Sync

end PD3
