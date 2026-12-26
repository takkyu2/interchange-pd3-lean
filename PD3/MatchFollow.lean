module

public import PD3.MatchFrame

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

def follow (x : Root n s m) (L : List (Tick s m)) :=
  move (table n s m) x.1.2.2 (L.flatMap (row n))

theorem follow_append (x : Root n s m) (P Q : List (Tick s m)) (v : Point 3 n) :
    follow x (P ++ Q) v = follow x Q (follow x P v) := by
  rw [follow,List.flatMap_append,move_append]; rfl

theorem follow_last (x : Root n s m) (L : List (Tick s m)) (a : Tick s m) (v : Point 3 n) :
    follow x (L ++ [a]) v = frame x a (follow x L v) := by
  rw [follow_append]
  simp [follow,frame]

theorem follow_reverse (g : Regular x) (L : List (Tick s m)) (v : Point 3 n) :
    follow x L.reverse v = move (table n s m) x.1.2.2 (L.flatMap (row n)).reverse v := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons,follow_last,ih,List.flatMap_cons,List.reverse_append,move_append,
      frame_inverse g]

theorem follow_whole (x : Root n s m) (v : Point 3 n) :
    follow x (ticks s m) v = cycleOf x.1 v := by
  rw [follow,List.flatMap_def]
  change move _ _ (rows n s m).flatten _ = _
  rw [rows_order]
  rfl

theorem tighten (x : Root n s m) (b : 2*B+1 < side n)
    (d : (tor n).dist (place x z) (place x v) ≤ B) (h : Close (B+1) z v) :
    Close B z v := by
  obtain ⟨r,hr,cr⟩ := (world n).lift (z+x.2.val) _ d
  have p := (world n).short b
    (cr.symm.extend (h.translate x.2.val) (by omega)) hr
  rw [p] at cr
  intro i
  simpa only [Pi.add_apply,add_sub_add_right_eq_sub] using cr i

theorem follow_pair (g : Regular x) (f : Regular y) (e : See H x y)
    (b : 2*B+1 < side n) (l : Close R 0 z) (r : R+B+1 ≤ H)
    (L : List (Tick s m))
    (h : ∀ A : List (Tick s m), A.Sublist L →
      (tor n).dist (place x z) (follow x A (place x z)) ≤ B) :
    ∃ v, Close B z v ∧ follow x L (place x z) = place x v ∧
      follow y L (place y z) = place y v := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨z,Close.refl B z,rfl,rfl⟩
  | append_singleton L a ih =>
    obtain ⟨u,c,d,k⟩ := ih fun A j =>
      h A (j.trans (List.sublist_append_left L [a]))
    obtain ⟨v,p,u₁,u₂⟩ := frame_pair g f e a (l.tri c) r
    have w := h _ (List.Sublist.refl _)
    rw [follow_last,d,u₁] at w
    exact ⟨v,tighten x b w (c.tri p),by rw [follow_last,d,u₁],by rw [follow_last,k,u₂]⟩

theorem pair_forward (g : Regular x) (f : Regular y) (e : See H x y)
    (b : 2*B+1 < side n) (l : Close R 0 z) (r : R+B+1 ≤ H)
    (h : Local B (moveRoot z x)) :
    ∃ v, Close B z v ∧ cycleOf x.1 (place x z) = place x v ∧
      cycleOf y.1 (place y z) = place y v := by
  simp_rw [← follow_whole]
  refine follow_pair g f e b l r _ fun A j => h.1 _ ?_
  rw [← rows_order]
  exact j.flatMap (row n)

theorem pair_back (g : Regular x) (f : Regular y) (e : See H x y)
    (b : 2*B+1 < side n) (l : Close R 0 z) (r : R+B+1 ≤ H)
    (h : Local B (moveRoot z x)) (L : List (Tick s m)) (t : L.Sublist (ticks s m)) :
    ∃ v, Close B z v ∧ follow x L (place x v) = place x z ∧
      follow y L (place y v) = place y z := by
  have h₀ (A : List (Tick s m)) (j : A.Sublist L.reverse) :
      (tor n).dist (place x z) (follow x A (place x z)) ≤ B := by
    have v := follow_reverse g A.reverse (place x z)
    rw [List.reverse_reverse] at v
    rw [v]
    refine h.2 _ (List.Sublist.reverse ?_)
    rw [← rows_order]
    have u := j.reverse
    rw [List.reverse_reverse] at u
    exact (u.trans t).flatMap (row n)
  obtain ⟨v,p,u,w⟩ := follow_pair g f e b l r _ h₀
  have k {k : ℕ} (x : Root k s m) (g : Regular x)
      (u : follow x L.reverse (place x z) = place x v) :
      follow x L (place x v) = place x z := by
    rw [← u,follow_reverse g,follow]
    simpa using move_back (table k s m) x.1.2.2 (L.flatMap (row k)).reverse (place x z)
  exact ⟨v,p,k x g u,k y f w⟩

end Gap.Sync

end PD3
