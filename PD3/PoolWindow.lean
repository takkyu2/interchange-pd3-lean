module

public import PD3.PoolFlat

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Pool

open Toth34 Toth34.Readers
variable {Ω A B C : Type} [Fintype Ω] (P : Law Ω) {F : Ω → A} {G : Ω → B}
  {H : Ω → C} {f g : Ω → ℝ} {x y : Ω} {a b t : ℝ}

open Toth34.Grid
open Harmonic (clip)
variable {T : Vec → Ω → Ω} {M N R : ℕ} {u v z : Vec} {τ : Ω → ℝ}

abbrev Cube (R : ℕ) := ↥(cube (0 : Vec) R)

def view (T : Vec → Ω → Ω) (O : Ω → A) (R : ℕ) (x : Ω) (u : Cube R) :=
  O (T u.val x)

omit [Fintype Ω] in
theorem view_agree {O : Ω → A} (q : view T O R x = view T O R y)
    (h : Close R 0 z) : O (T z x) = O (T z y) :=
  congrFun q ⟨z,in_cube.mpr h⟩

omit [Fintype Ω] in
theorem enlarge (T : Vec → Ω → Ω) (O : Ω → A) (h : M ≤ R) :
    Refines (view T O R) (view T O M) := by
  intro x y e
  ext u
  exact view_agree e ((in_cube.mp u.property).mono h)

theorem translate_view (t : Stationary P T) (O : Ω → A) (h : R+N ≤ M) :
    RefinesBox T (view T O M) (view T O R) N := by
  intro z hz x y e
  ext u
  have w := (in_cube.mp u.property).translate (-z)
  rw [zero_add] at w
  have q : Close N 0 (-z) := fun i => by simpa [Close] using hz i
  have l := view_agree (x := T z x) (y := T z y) e (q.extend w (by omega : N+R ≤ M))
  rw [t.2.2,t.2.2,neg_add_cancel_right] at l
  exact l

theorem line_apart (z : Vec) (i : Fin 3) {j k : ℕ} (h : 2*R < Nat.dist j k)
    (p : Close R 0 u) (q : Close R 0 v) :
    u + (stride i j + z) ≠ v + (stride i k + z) := by
  intro e
  have l := p.translate (stride i j + z)
  have r := q.translate (stride i k + z)
  rw [e,zero_add] at l
  rw [zero_add] at r
  have b := path_separate i z j k (l.tri r.symm)
  omega

def Unbiased (τ : Ω → ℝ) (F : Ω → A) :=
  ∀ f : A → ℝ, P.E (fun x => τ x*f (F x)) = 0

def Detached (F G : Ω → A) :=
  ∀ f : A → ℝ, P.E (fun x => f (F x)*f (G x)) =
    P.E (fun x => f (F x)) * P.E (fun x => f (G x))

theorem factor (h : Refines F f) : ∃ g : A → ℝ, f = g ∘ F := by
  classical
  let g (a : A) := if m : ∃ x, F x = a then f m.choose else 0
  exact ⟨g,funext fun x => by
    have m : ∃ y, F y = F x := ⟨x,rfl⟩
    rw [comp_apply,show g (F x) = _ from dite_eq_left m]
    exact (h m.choose_spec).symm⟩

theorem unbiased_avg (h : Unbiased P τ F) (x : Ω) : avg P F τ x = 0 := by
  have e := h (fun a => ind (a = F x))
  simp only [mul_comm (τ _) _] at e
  rw [avg,Law.cond,e,zero_div]

theorem exact_mix {s : ℕ → Ω → Ω} (p : ∀ j, Preserves P (s j))
    (h : ∀ j < R, ∀ k < R, M < Nat.dist j k → Detached P (F ∘ s j) (F ∘ s k))
    (b a : ℝ) : Mix P F s M R b a := by
  intro f hf _ j lj k lk d
  obtain ⟨g,rfl⟩ := factor hf
  have m := h j lj k lk d g
  simp only [comp_apply] at m ⊢
  rw [m,p j (fun y => g (F y)),p k (fun y => g (F y)),← _root_.sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Gap.Pool

end PD3
