module

public import PD3.Centers

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J j k r R : ℕ} (C : Chart 3 N G) {q : ℝ}


def near (G : Ground X) (R : ℕ) (edge : I → Bond X) (x : X) (v w : I → Bool) :=
  ∀ i, G.dist x (edge i).x ≤ R+1 → v i = w i

/-- An exit witnessed already by the local bits. -/
def rapid (G : Ground X) (R : ℕ) (q : ℝ) (S : Schedule I X) (w : I → Bool) (x : X) :=
  ∀ v, near G R S.edge x v w → 1 ≤ G.escape S.edge q S.order.reverse R v x

def fired (S : Schedule I X) (l : List I) (w : I → Bool) (x : X) :=
  ∃ i ∈ l, (S.edge i).Touch x ∧ w i = true

def hotAt (G : Ground X) (R : ℕ) (q : ℝ) (S : Schedule I X) (l : List I) (w : I → Bool) (y : X) :=
  ∃ x ∈ ball G y (R+16), rapid G R q S w x ∨ fired S l w x

def hot (G : Ground X) (R : ℕ) (q : ℝ) (S : Schedule I X) (l : List I) (w : I → Bool) :=
  univ.filter (hotAt G R q S l w)

omit [DecidableEq I] [Fintype I] in
theorem hot_iff {S : Schedule I X} {l : List I} {w : I → Bool} {x : X} :
    x ∈ hot G R q S l w ↔ hotAt G R q S l w x := by simp [hot]

omit [Fintype X] [Fintype I] [DecidableEq I] in
theorem boost_found (edge : I → Bond X) (v : I → Bool) (a : 0 ≤ q)
    (l : List I) (f : X → ℝ) (h : ∀ y, 0 ≤ f y) (x : X) :
    f x ≤ grow edge (extra q v) l f x := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    have k (i : I) : 0 ≤ extra q v i := add_nonneg a (ind_mem _).1
    exact ih.trans ((edge i).boost_ge (k i) (grow.nonneg k l h) _)

omit [Fintype X] [Fintype I] [DecidableEq I] in
theorem one_back {x y : X} {e : Bond X} (k : e ∈ G.edges) {b : Bool}
    (w v : Bool) (c : b = true → w = true)
    (a : G.dist x e.x ≤ R+1 → v = w) (f : X → ℝ)
    (h : ∀ z, G.far x R z ≤ f z) (d : 1 ≤ f y) (p : 0 ≤ q) :
    1 ≤ e.boost (q + ind (v = true)) f ((if b then Equiv.swap e.x e.y else Equiv.refl X) y) := by
  have h' (z) : 0 ≤ f z := (show 0 ≤ G.far x R z from (ind_mem _).1).trans (h z)
  have r := e.boost_ge (show 0 ≤ q + ind (v = true) from add_nonneg p (ind_mem _).1) h'
  cases b
  · exact d.trans (r y)
  simp only [↓reduceIte]
  let z := Equiv.swap e.x e.y y
  by_cases s : R < G.dist x z
  · have u := h z
    rw [Ground.far,ind_true s] at u
    exact u.trans (r z)
  by_cases u : e.Touch z
  case neg =>
    have l := Equiv.swap_apply_of_ne_of_ne (not_or.mp u).1 (not_or.mp u).2
    have e' : y = z := by simpa [z] using l
    exact (d.trans_eq (congrArg f e')).trans (r z)
  have t : G.dist x e.x ≤ R+1 := by
    have l := G.step x _ k
    rcases u with e'|e' <;> rw [e'] at s <;> omega
  have k := (a t).trans (c rfl)
  have g : Equiv.swap e.x e.y z = y := by simp [z]
  change 1 ≤ e.boost _ _ z
  rw [Bond.boost,ite_eq_left u,g,ind_true k]
  exact le_add_of_nonneg_of_le (h' z) (one_le_mul_of_one_le_of_one_le (by linarith) d)

variable (D : Probe I X)

theorem partial_escape (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges) {x y : X}
    (b : R < G.dist x y) {v : I → Bool} (hv : near G R D.C.edge x v D.w)
    (j : ℕ) :
    1 ≤ grow D.C.edge (extra q v) (trace D.C₀.next D.i₀ j).reverse
      (G.far x R) (D.atStep y j).2 := by
  induction j with
  | zero => simp [Probe.at_entry,Ground.far,b]
  | succ j ih =>
    let i := D.C₀.next^[j] D.i₀
    have f : trace D.C₀.next D.i₀ (j+1) = trace D.C₀.next D.i₀ j ++ [i] := by
      rw [trace_add]
      simp [trace,i]
    have g : (D.atStep y (j+1)).2 = D.C₀.action (D.setting false) i (D.atStep y j).2 := by
      rw [D.at_next]
      change D.C₀.action (D.setting false) (D.atStep y j).1 _ = _
      rw [D.at_fst]
    rw [f,List.reverse_append,List.reverse_singleton,List.singleton_append,g]
    exact one_back (b := D.setting false i) (e i) (D.w i) (v i)
      (fun h => by
        by_cases r : i ∈ D.bits
        · simpa [Probe.setting,blend,r] using h
        simp [Probe.setting,blend,r] at h)
      (hv i) _ (boost_found D.C.edge v a _ _ (fun _ => (ind_mem _).1)) ih a

theorem fast (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges) {x y : X}
    (b : R < G.dist x y) {j : ℕ} (k : j < Fintype.card I) (m : (D.atStep y j).2 = x) :
    rapid G R q D.C D.w x := by
  intro v hv
  have t : trace D.C₀.next D.i₀ (Fintype.card I) = D.C.order := D.C.first_tour
  rw [← Nat.add_sub_of_le k.le,trace_add] at t
  rw [Ground.escape,← t,List.reverse_append,grow.append]
  have y' := partial_escape D a e b hv j
  rw [m] at y'
  exact y'.trans (boost_found _ _ a _ _ (grow.nonneg
    (fun _ => add_nonneg a (ind_mem _).1) _ (fun _ => (ind_mem _).1)) _)

omit [DecidableEq X] [Fintype X] in
theorem warm {l : List I} {x : X} (u : ¬ D.calm l x) : fired D.C l D.w x := by
  unfold Probe.calm at u
  push Not at u
  obtain ⟨i,hi,r,h⟩ := u
  exact ⟨i,hi,r,by simpa using h⟩

include C in
theorem danger (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges) {l : List I}
    {x : X} (u : ¬ D.secure G R l x) :
    ball G x 16 ⊆ hot G R q D.C l D.w := by
  intro y hy
  rw [hot_iff,hotAt]
  have b := mem_ball.mp hy
  rw [C.symm] at b
  unfold Probe.secure at u
  rcases not_and_or.mp u with k|k
  · push Not at k
    obtain ⟨z,hz,f⟩ := k
    exact ⟨z,mem_ball.mpr ((C.triangle b hz).trans (by omega)),Or.inr (warm D f)⟩
  push Not at k
  obtain ⟨z,j,w,h,d⟩ := k
  exact ⟨x,mem_ball.mpr (b.trans (by omega)),Or.inl (fast D a e d w h)⟩

end Alarm
end Gap

end PD3
