module

public import PD3.LinkTest

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Dyadic
open Gap
variable {X : Type} [DecidableEq X] [Fintype X] {x : X} {f : X → X}
  {a j i J M T m t : ℕ} {w : X → ℕ → ℝ}

/-- A large excursion has two large displacements with more than
a legs in between. No independence or choice of a preferred starting
site is needed. -/
theorem split_excursion (f : ℕ → ℝ) (z : f 0 = 0) {p : ℝ} (u : 0 ≤ p)
    (h : ∀ i j : ℕ, |f (i+j) - f i| ≤ j*p)
    (k : 4*((a:ℝ)+2)*p < |f T|) :
    ∃ i j : ℕ, a + i < j ∧ j ≤ T ∧ |f T| ≤ 4*|f i| ∧ |f T| ≤ 4*|f T - f j| := by
  have b : 0 < |f T| := lt_of_le_of_lt (by positivity) k
  have y : ∃ i : ℕ, |f T| ≤ 2*|f i| := ⟨T,by linarith⟩
  let i := Nat.find y
  have e : |f T| ≤ 2 * |f i| := Nat.find_spec y
  have v : i ≤ T := Nat.find_min' y (by linarith)
  have ip : 0 < i := Nat.pos_of_ne_zero fun d => by
    rw [d,z,abs_zero] at e
    linarith
  have g : 2 * |f (i-1)| < |f T| := lt_of_not_ge (Nat.find_min y (show i-1 < i by omega))
  let j := i+a+1
  have low (l : ℕ) (p₁ : i ≤ l) (p₂ : l ≤ j) : 4*|f l| < 3*|f T| := by
    have c : l - (i-1) ≤ a+2 := by unfold j at p₂; omega
    have d : ((l-(i-1):ℕ):ℝ) ≤ (a:ℝ)+2 := by exact_mod_cast c
    have q := (h (i-1) (l-(i-1))).trans (mul_le_mul_of_nonneg_right d u)
    rw [Nat.add_sub_of_le (show i-1 ≤ l by omega)] at q
    linarith only [q,g,k,abs_sub_abs_le_abs_sub (f l) (f (i-1))]
  have l : j ≤ T := le_of_not_gt fun r => by linarith only [low T v r.le,b]
  refine ⟨i,j,by unfold j; omega,l,by linarith,?_⟩
  linarith only [low j (by unfold j; omega) le_rfl,abs_sub_abs_le_abs_sub (f T) (f j)]

end Dyadic

namespace Dyadic
open Gap
variable {X : Type} [DecidableEq X] [Fintype X] {x : X} {f : X → X}
  {a j i J M T m t : ℕ} {w : X → ℕ → ℝ}

def chunk (f : X → X) (w : X → ℕ → ℝ) (x : X) (J t m : ℕ) :=
  ∑ j ∈ range m, ∑ i ∈ range J, if j+2^i ≤ m then w (f^[t+j] x) i else 0

omit [DecidableEq X] [Fintype X] in
theorem chunk_nn (h : ∀ x i, 0 ≤ w x i) : 0 ≤ chunk f w x J t m :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split; apply h; exact le_rfl

/-- Each departure site is counted at most once for a given dyadic length. -/
theorem chunk_pay (s : Set.InjOn (fun j => f^[j] x) ↑(range T)) (u : t+m ≤ T)
    {g : X → ℕ → ℝ} (a : ∀ y i, 0 ≤ g y i)
    (b : ∀ j i : ℕ, j + 2^i ≤ m → w (f^[t+j] x) i ≤ g (f^[t+j] x) i) :
    chunk f w x J t m ≤ ∑ y, ∑ i ∈ range J, g y i := by
  let r (j : ℕ) := f^[t+j] x
  have y (j) (h : j ∈ range m) : t+j ∈ range T := mem_range.mpr (by
    have := mem_range.mp h
    omega)
  have d : Set.InjOn r ↑(range m) := fun j hj k hk e =>
    Nat.add_left_cancel (s (y j hj) (y k hk) e)
  have h : ∑ z ∈ (range m).image r, ∑ i ∈ range J, g z i ≤ ∑ z, ∑ i ∈ range J, g z i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg fun _ _ => a ..)
  rw [sum_image d] at h
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun i _ => ?_) h
  split
  · exact b _ _ ‹_›
  exact a ..

theorem pay_scaled (s : Set.InjOn (fun j => f^[j] x) ↑(range T)) (u : t+m ≤ T)
    {g : X → ℕ → ℝ} (a : ∀ y i, 0 ≤ g y i) (c : ℝ)
    (b : ∀ j i : ℕ, j + 2^i ≤ m → c * w (f^[t+j] x) i ≤ g (f^[t+j] x) i) :
    c * chunk f w x J t m ≤ ∑ y, ∑ i ∈ range J, g y i := by
  have h := chunk_pay (w := fun y i => c * w y i) (J := J) s u a b
  simpa only [chunk,mul_sum,mul_ite,mul_zero] using h

omit [DecidableEq X] [Fintype X] in
theorem linked_inside (s : Set.InjOn (fun j => f^[j] x) ↑(range T)) (v : T ≤ M)
    {r z l k : ℕ} (u : r + l + a < z) (b : z + k ≤ T) :
    linked (f^[r] x) (f^[z] x) a l k M f := by
  refine ⟨z-r,by omega,by omega,?_,?_⟩
  · rw [← iterate_add_apply,Nat.sub_add_cancel (by omega)]
  have h (i) (p : i ∈ range (z-r+k)) : i+r ∈ range T :=
    mem_range.mpr (by have := mem_range.mp p; omega)
  intro i hi j hj e
  refine Nat.add_right_cancel (s (h i hi) (h j hj) ?_)
  simp only [iterate_add_apply]
  exact e

end Dyadic

end PD3
