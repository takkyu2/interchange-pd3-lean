module

public import PD3.PoolCovariance
public import Toth34.Cube

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Pool

open Toth34 Toth34.Readers
variable {Ω A B C : Type} [Fintype Ω] (P : Law Ω) {F : Ω → A} {G : Ω → B}
  {H : Ω → C} {f g : Ω → ℝ} {x y : Ω} {a b t : ℝ}

open Toth34.Grid
abbrev Vec := Coord 3
variable {T : Vec → Ω → Ω} {M N R : ℕ} {u v z : Vec} {τ : Ω → ℝ}

def Stationary (T : Vec → Ω → Ω) :=
  (∀ u, Preserves P (T u)) ∧ (∀ x, T 0 x = x) ∧
    ∀ u v x, T u (T v x) = T (u+v) x

def Invariant (T : Vec → Ω → Ω) (τ : Ω → ℝ) := ∀ z x, τ (T z x) = τ x

def stride (i : Fin 3) (k : ℕ) : Vec := fun j => if j = i then k else 0

def path (T : Vec → Ω → Ω) (i : Fin 3) (z : Vec) (k : ℕ) := T (stride i k + z)

def slope (T : Vec → Ω → Ω) (f : Ω → ℝ) (i : Fin 3) (x : Ω) :=
  f (T (stride i 1) x) - f x

theorem path_separate (i : Fin 3) (z : Vec) (k m : ℕ)
    (h : Close N (stride i k+z) (stride i m+z)) : Nat.dist k m ≤ N := by
  have w := h i
  simp [stride,abs_le] at w
  unfold Nat.dist
  omega

theorem stride_small (i : Fin 3) (N : ℕ) : Close N 0 (stride i N) := by
  intro j
  simp only [stride,Pi.zero_apply,abs_le]
  split <;> omega

theorem slope_mean (t : Stationary P T) (f : Ω → ℝ) (i : Fin 3) :
    P.E (slope T f i) = 0 := by
  unfold slope
  rw [Law.sub,t.1 _ f,sub_self]

theorem slope_sum (t : Stationary P T) (f : Ω → ℝ) (i : Fin 3) (z : Vec) (N : ℕ) (x : Ω) :
    (∑ j ∈ range N, slope T f i (path T i z j x)) =
      f (T (stride i N + z) x) - f (T z x) := by
  have e : stride i 0 = 0 := funext fun k => by simp [stride]
  have w (j : ℕ) : stride i 1 + (stride i j + z) = stride i (j+1) + z := by
    ext k
    simp only [Pi.add_apply,stride]
    split <;> omega
  simp only [slope,path,t.2.2,w]
  rw [sum_range_sub (fun j => f (T (stride i j + z) x)),e,zero_add]

theorem translate_mix (t : Stationary P T) (i : Fin 3) (z : Vec)
    (h : Mix P F (path T i 0) M R b a) : Mix P F (path T i z) M R b a := by
  intro g q hg j hj k hk e
  have w := h g q hg j hj k hk e
  have y := t.1 z (fun x => g (path T i 0 j x) * g (path T i 0 k x))
  simp only [path,add_zero,t.2.2] at y
  simp only [path,add_zero] at w
  exact y.trans_le w

omit [Fintype Ω] in
theorem sign_slope (w : Invariant T τ) (f : Ω → ℝ) (i : Fin 3) (x : Ω) :
    slope T (fun y => τ y*f y) i x = τ x * slope T f i x := by
  simp only [slope,w _ _,mul_sub]

def RefinesBox (T : Vec → Ω → Ω) (G : Ω → B) (H : Ω → C) (R : ℕ) :=
  ∀ z, Close R 0 z → Refines (G ∘ T z) H

open Harmonic (clip)

theorem straight (t : Stationary P T) (i : Fin 3) (q : Close R 0 z)
    (l : N ≤ R) (w : Mix P F (path T i 0) M R b a)
    (h : Refines G F) (j : RefinesBox T G H (2*R))
    (f : Ω → ℝ) (hb : 0 ≤ b)
    (e : norm₁ P (slope T f i - clip b ∘ slope T f i) ≤ a) (ha : 0 ≤ a)
    (r : (2*(M:ℝ)+1)*b^2 ≤ R*a^2)
    (m : score P G (clip b ∘ slope T f i) - score P F (clip b ∘ slope T f i) ≤ a^2) :
    norm₁ P (avg P H (fun x => f (T (stride i N + z) x) - f (T z x))) ≤ 4*R*a := by
  have y (k : ℕ) (hk : k < R) : Refines (G ∘ path T i z k) H := by
    have g := (stride_small i k).translate z
    rw [zero_add] at g
    exact j _ (q.extend g (by omega))
  simp_rw [← slope_sum P t]
  exact segment_bound P l (translate_mix P t i z w) (fun _ _ => t.1 _) h y _
    (slope_mean P t f i) hb e ha r m

end Gap.Pool

end PD3
