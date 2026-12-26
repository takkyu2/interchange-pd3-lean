module

public import PD3.MotionPrice

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Sync

open Toth34 Toth34.Readers Toth34.Route
variable {I X : Type} [DecidableEq X] [Fintype I] [DecidableEq I] (S : Schedule I X)
  {G : Ground X} {l L : List I} {x y : X} {w : I → Bool} {q : ℝ} {R : ℕ}

def move (w : I → Bool) (l : List I) (x : X) : X :=
  l.foldl (fun y i => S.circuit.action w i y) x

theorem move_nil (w : I → Bool) (x : X) : move S w [] x = x := rfl

theorem move_cons (i : I) (w : I → Bool) (l : List I) (x : X) :
    move S w (i::l) x = move S w l (S.circuit.action w i x) := rfl

theorem move_append (w : I → Bool) (l r : List I) (x : X) :
    move S w (l ++ r) x = move S w r (move S w l x) := List.foldl_append

theorem move_back (w : I → Bool) (l : List I) (x : X) :
    move S w l.reverse (move S w l x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons,move_append,move_cons,move_cons,ih,move_nil,Circuit.action]
    split <;> simp

theorem move_charge (a : 0 ≤ q) (w : I → Bool) (i : I) (f : X → ℝ)
    (h : ∀ x, 0 ≤ f x) (x : X) :
    f (S.circuit.action w i x) ≤ (S.edge i).boost (extra q w i) f x := by
  have v := (S.edge i).boost_ge (show 0 ≤ extra q w i from add_nonneg a (ind_mem _).1) h x
  rw [Circuit.action]
  split
  · rename_i b
    by_cases u : (S.edge i).Touch x
    · rw [Bond.boost,ite_eq_left u,extra,ind_true b]
      exact le_add_of_nonneg_of_le (h x) (le_mul_of_one_le_left (h _) (by linarith))
    change f (Equiv.swap (S.edge i).x (S.edge i).y x) ≤ _
    rw [Equiv.swap_apply_of_ne_of_ne (not_or.mp u).1 (not_or.mp u).2]
    exact v
  exact v

theorem move_sub (a : 0 ≤ q) (w : I → Bool) (u : l.Sublist L) (f : X → ℝ)
    (h : ∀ x, 0 ≤ f x) (x : X) :
    f (move S w l x) ≤ grow S.edge (extra q w) L f x := by
  have z (i) : 0 ≤ extra q w i := add_nonneg a (ind_mem _).1
  induction u generalizing x with
  | slnil => exact le_rfl
  | @cons l L i s ih =>
    exact (ih x).trans ((S.edge i).boost_ge (z i) (grow.nonneg z L h) x)
  | @cons_cons l L i s ih =>
    exact (ih _).trans (move_charge S a w i _ (grow.nonneg z L h) x)

def Stays (G : Ground X) (L : List I) (R : ℕ) (w : I → Bool) (x : X) :=
  ∀ l : List I, l.Sublist L → G.dist x (move S w l x) ≤ R

theorem stays_cost (G : Ground X) (a : 0 ≤ q) (L : List I) (R : ℕ)
    (w : I → Bool) (x : X) :
    ind (¬Stays S G L R w x) ≤ G.escape S.edge q L R w x := by
  by_cases h : Stays S G L R w x
  · rw [ind_false (not_not.mpr h)]
    exact G.escape_nonneg _ a _ _ _ _
  rw [ind_true h]
  unfold Stays at h
  push Not at h
  obtain ⟨l,g,y⟩ := h
  have b := move_sub S a w g (G.far x R) (fun _ => (ind_mem _).1) x
  exact (show G.far x R (move S w l x) = 1 by rw [Ground.far,ind_true y]).symm.le.trans b

theorem stays_mean (p : I → Law Bool) (v : ∀ i, (p i).mass true = q)
    (a : 0 ≤ q) (b : q ≤ 1/128) (A : List (List I)) (g : ∀ l ∈ A, G.Sweep S.edge l)
    (d : A.flatten.Nodup) (x : X) {u : ℝ} (hu : 0 < u) (hr : 512*u ≤ R)
    (hb : A.length*q ≤ 2*u) :
    (joint p).prob (fun w => ¬Stays S G A.flatten R w x) ≤ 1/u :=
  ((joint p).mono fun w => stays_cost S G a A.flatten R w x).trans
    (Ground.escape_mean p v a b A g d x R hu hr hb)

theorem stays_both (p : I → Law Bool) (v : ∀ i, (p i).mass true = q)
    (a : 0 ≤ q) (b : q ≤ 1/128) (A : List (List I)) (g : ∀ l ∈ A, G.Sweep S.edge l)
    (d : S.order = A.flatten) (x : X) {u : ℝ} (hu : 0 < u) (hr : 512*u ≤ R)
    (hb : A.length*q ≤ 2*u) :
    (joint p).prob (fun w =>
      ¬(Stays S G S.order R w x ∧ Stays S G S.order.reverse R w x)) ≤ 2/u := by
  let B := (A.map List.reverse).reverse
  have f : S.order.reverse = B.flatten := by simp [B,d,List.reverse_flatten]
  have h : ∀ l ∈ B, G.Sweep S.edge l := by
    intro l hl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
    exact (g _ hj).rev
  have a₁ := stays_mean S p v a b A g (d ▸ S.nodup) x hu hr hb
  have a₂ := stays_mean S p v a b B h (by rw [← f]; exact List.nodup_reverse.mpr S.nodup) x hu hr
    (by simpa [B] using hb)
  simp only [not_and_or]
  rw [f,d]
  exact (Alarm.or_le _ _ _).trans ((add_le_add a₁ a₂).trans_eq (by ring))

end Gap.Sync

end PD3
