module

public import PD3.Chunk

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Dyadic
open Gap
variable {X : Type} [Fintype X] {x : X} {f : X → X}
  {a j i J M T m t : ℕ} {w : X → ℕ → ℝ}

def couple (f : X → X) (w : X → ℕ → ℝ) (a M : ℕ) (y : X) (i : ℕ) (z : X) (k : ℕ) :=
  w y i * w z k * ind (linked y z a (2^i) (2^k) M f)

def coupled (f : X → X) (w : X → ℕ → ℝ) (J a M : ℕ) :=
  ∑ y, ∑ i ∈ range J, ∑ z, ∑ k ∈ range J, couple f w a M y i z k

omit [Fintype X] in
theorem couple_nn (h : ∀ x i, 0 ≤ w x i) (y : X) (i : ℕ) (z : X) (k : ℕ) :
    0 ≤ couple f w a M y i z k :=
  mul_nonneg (mul_nonneg (h ..) (h ..)) (ind_mem _).1

theorem coupled_nn (h : ∀ x i, 0 ≤ w x i) : 0 ≤ coupled f w J a M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => couple_nn h ..

theorem chunk_product (s : Set.InjOn (fun j => f^[j] x) ↑(range T)) (v : T ≤ M)
    (u : a+i < j) (hj : j ≤ T) (h : ∀ x i, 0 ≤ w x i) :
    chunk f w x J 0 i * chunk f w x J j (T-j) ≤ coupled f w J a M := by
  rw [mul_comm,coupled]
  refine pay_scaled s (by omega) (fun y l => sum_nonneg fun z _ =>
    sum_nonneg fun k _ => couple_nn h y l z k) _ ?_
  intro r l d
  rw [mul_comm]
  refine pay_scaled s (by omega) (fun z k => couple_nn h _ l z k) _ ?_
  intro z k b
  unfold couple
  rw [ind_true (linked_inside s v (by omega) (by omega)),mul_one]

theorem coupled_le (h : ∀ x i, 0 ≤ w x i) :
    coupled f w J a M ≤ (∑ y, ∑ i ∈ range J, w y i)^2 := by
  rw [_root_.sq,sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun k _ => mul_le_of_le_one_right (mul_nonneg (h ..) (h ..)) (ind_mem _).2

end Dyadic

namespace Dyadic
open Gap
variable {X : Type} [Fintype X] {x : X} {f : X → X}
  {a j i J M T m t : ℕ} {w : X → ℕ → ℝ}

omit [Fintype X] in
theorem chunk_energy (F : ℕ → ℝ) (u : t+m ≤ T)
    (d : Nat.log 2 (T+1) ≤ J) (h : ∀ x i, 0 ≤ w x i)
    (b : ∀ i j : ℕ, j+2^i ≤ T → (F (j+2^i) - F j)^2 ≤ (2:ℝ)^i * w (f^[j] x) i) :
    (F (t+m) - F t)^2 ≤ 4*J * chunk f w x J t m := by
  have v := segment (f := fun j => F (t+j)) (t := m)
    (w := fun i j => if j+2^i ≤ m then w (f^[t+j] x) i else 0) J
    ((Nat.log_mono_right (Nat.succ_le_succ (show m ≤ T by omega))).trans d)
    (fun _ _ => by split; exact h ..; exact le_rfl)
    (fun i j p => by rw [ite_eq_left p,← Nat.add_assoc]; exact b _ _ (by omega))
  rwa [Nat.add_zero] at v

theorem two_chunk_square {L U W : ℝ}
    (l : |L| ≤ 4*|U|) (r : |L| ≤ 4*|W|)
    {A B : ℝ} (c : U^2 ≤ 4*J*A) (d : W^2 ≤ 4*J*B) :
    L^4 ≤ (4:ℝ)^4 * (4*J)^2 * (A*B) := by
  have lc := pow_le_pow_left₀ (abs_nonneg _) l 2
  have rc := pow_le_pow_left₀ (abs_nonneg _) r 2
  rw [sq_abs,mul_pow,sq_abs] at lc rc
  have a := lc.trans (mul_le_mul_of_nonneg_left c (sq_nonneg _))
  have b := rc.trans (mul_le_mul_of_nonneg_left d (sq_nonneg _))
  linarith only [mul_le_mul a b (sq_nonneg _) ((sq_nonneg _).trans a)]

/-- The sum on the right does not pay for the choice of maximizing
start or duration. Only the two charged subarcs are counted. -/
theorem excursion_bound (F : ℕ → ℝ) (z : F 0 = 0) {p : ℝ} (u : 0 ≤ p)
    (h : ∀ i j : ℕ, |F (i+j) - F i| ≤ j*p)
    (s : Set.InjOn (fun j => f^[j] x) ↑(range T)) (v : T ≤ M)
    (d : Nat.log 2 (T+1) ≤ J) (c : ∀ x i, 0 ≤ w x i)
    (b : ∀ i j : ℕ, j+2^i ≤ T → (F (j+2^i) - F j)^2 ≤ (2:ℝ)^i * w (f^[j] x) i) (a : ℕ) :
    F T ^ 4 ≤ (4*((a:ℝ)+2)*p)^4 + (4:ℝ)^4 * (4*J)^2 * coupled f w J a M := by
  rcases le_or_gt |F T| (4*((a:ℝ)+2)*p) with r|r
  · have e := pow_le_pow_left₀ (abs_nonneg _) r 4
    rw [Even.pow_abs (by decide : Even 4)] at e
    exact le_add_of_le_of_nonneg e (mul_nonneg (by positivity) (coupled_nn c))
  obtain ⟨i,j,g,l,k,y⟩ := split_excursion F z u h r
  have l₁ := chunk_energy (m := i) (t := 0) F (by omega) d c b
  have l₂ := chunk_energy (m := T-j) (t := j) F (by omega) d c b
  rw [Nat.zero_add,z,sub_zero] at l₁
  rw [Nat.add_sub_of_le l] at l₂
  exact le_add_of_nonneg_of_le (by positivity) ((two_chunk_square k y l₁ l₂).trans
    (mul_le_mul_of_nonneg_left (chunk_product s v g l c) (by positivity)))

end Dyadic

end PD3
