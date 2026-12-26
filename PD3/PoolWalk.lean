module

public import PD3.PoolShift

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

def part (z : Vec) (k : ℕ) : Vec := fun i => if i.val < k then z i else 0

theorem part_close (q : Close R 0 z) (k : ℕ) : Close R 0 (part z k) := by
  intro i
  unfold part
  split
  · exact q i
  simp

theorem part_step (z : Vec) (i : Fin 3) :
    part z (i.val+1) = stride i (z i).natAbs + part z i.val ∨
    part z i.val = stride i (z i).natAbs + part z (i.val+1) := by
  rcases le_total 0 (z i) with t|t
  · left
    ext j
    by_cases a : j = i
    · subst j
      simp [part,stride,abs_of_nonneg t]
    have b : j.val ≠ i.val := fun u => a (Fin.ext u)
    simp only [part,stride,Pi.add_apply,ite_eq_right a,zero_add]
    split_ifs <;> first | rfl | omega
  right
  ext j
  by_cases a : j = i
  · subst j
    simp [part,stride,abs_of_nonpos t]
  have b : j.val ≠ i.val := fun u => a (Fin.ext u)
  simp only [part,stride,Pi.add_apply,ite_eq_right a,zero_add]
  split_ifs <;> first | rfl | omega

theorem distance_reverse (f g : Ω → ℝ) : norm₁ P (f-g) = norm₁ P (g-f) :=
  P.congr fun _ => abs_sub_comm ..

theorem three_legs (q : Close R 0 z) (f : Vec → Ω → ℝ)
    (h : ∀ i x k, Close R 0 x → k ≤ R → norm₁ P (f (stride i k+x) - f x) ≤ a) :
    norm₁ P (f z - f 0) ≤ 3*a := by
  have l (i : Fin 3) : norm₁ P (f (part z (i.val+1))-f (part z i.val)) ≤ a := by
    have e := q i
    simp only [Pi.zero_apply,abs_le] at e
    have m : (z i).natAbs ≤ R := by omega
    rcases part_step z i with t|t
    · rw [t]
      exact h _ _ _ (part_close q _) m
    rw [distance_reverse,t]
    exact h _ _ _ (part_close q _) m
  have g := norm_list P (range 3) (fun i x => f (part z (i+1)) x - f (part z i) x)
  have v (x : Ω) := sum_range_sub (fun k => f (part z k) x) 3
  simp only [v,
    show part z 3 = z by ext i;exact ite_eq_left i.isLt,
    show part z 0 = 0 by ext i;simp [part]] at g
  refine g.trans ((sum_le_sum (g := fun _ => a) fun i hi => l ⟨i,mem_range.mp hi⟩).trans_eq ?_)
  simp

theorem flat (t : Stationary P T) (w : ∀ i, Mix P F (path T i 0) M R b a)
    (h : Refines G F) (j : RefinesBox T G H (2*R)) (f : Ω → ℝ) (hb : 0 ≤ b)
    (e : ∀ i, norm₁ P (slope T f i - clip b ∘ slope T f i) ≤ a) (ha : 0 ≤ a)
    (r : (2*(M:ℝ)+1)*b^2 ≤ R*a^2)
    (m : ∀ i, score P G (clip b ∘ slope T f i) - score P F (clip b ∘ slope T f i) ≤ a^2)
    (q : Close R 0 z) :
    norm₁ P (avg P H (fun x => f (T z x) - f x)) ≤ 12*R*a := by
  let φ (u : Vec) := avg P H (f ∘ T u)
  have y (i : Fin 3) (u : Vec) (k : ℕ) (p : Close R 0 u) (l : k ≤ R) :
      norm₁ P (φ (stride i k+u)-φ u) ≤ 4*R*a := by
    have g := straight P t i p l (w i) h j f hb (e i) ha r (m i)
    rw [avg_sub] at g
    exact g
  have r₀ : avg P H (fun x => f (T z x) - f x) = φ z - φ 0 := by
    ext x
    simp only [φ,avg_sub,comp_def,t.2.1,Pi.sub_apply]
  rw [r₀]
  exact (three_legs P q φ y).trans_eq (by ring)

end Gap.Pool

end PD3
