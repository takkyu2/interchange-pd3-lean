module

public import PD3.EndpointDetection

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks Marks Gap Gap.Wind VectorOrder
variable {s η K : ℝ} {n r k m j : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {y : I → Point 3 n}

section
variable {X Y : Type} {A : Finset X} {f g : X → ℝ} {c : ℝ}

def over (A : Finset X) (f : X → ℝ) := (∑ i ∈ A, f i) / A.card

theorem over_const (h : A.Nonempty) (x : ℝ) : over A (fun _ => x) = x := by
  have b : (A.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr h)).ne'
  rw [over,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ x b]

theorem over_le (p : 0 ≤ c) (u : ∀ i ∈ A, f i ≤ c) : over A f ≤ c := by
  rcases A.eq_empty_or_nonempty with e|h
  · simp [over,e,p]
  exact (div_le_div_of_nonneg_right (sum_le_sum u) (Nat.cast_nonneg _)).trans_eq (over_const h c)

theorem over_abs (p : 0 ≤ c) (u : ∀ i ∈ A, |f i| ≤ c) : |over A f| ≤ c := by
  rw [over,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) A.card)]
  exact (div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (Nat.cast_nonneg _)).trans (over_le p u)

theorem over_congr (h : ∀ i ∈ A, f i = g i) : over A f = over A g :=
  congrArg (· / (A.card:ℝ)) (sum_congr rfl h)

theorem over_sub (A : Finset X) (f g : X → ℝ) :
    over A (fun i => f i - g i) = over A f - over A g := by
  rw [over,over,over,sum_sub_distrib,sub_div]

theorem over_image [DecidableEq Y] {u : X → Y} (p : Injective u)
    (A : Finset X) (f : Y → ℝ) : over (A.image u) f = over A (fun x => f (u x)) := by
  rw [over,over,card_image_of_injective _ p,sum_image p.injOn]

theorem over_expect [Fintype Y] (p : Law Y) (A : Finset X) (f : X → Y → ℝ) :
    p.E (fun y => over A (fun x => f x y)) = over A (fun x => p.E (f x)) := by
  simp only [over,div_eq_mul_inv,Law.mul_const]
  rw [Law.sum p A f]

def weight [DecidableEq X] (A : Finset X) (i : X) := if i ∈ A then 1/(A.card:ℝ) else 0

theorem over_weight [Fintype X] [DecidableEq X] (A : Finset X) (f : X → ℝ) :
    over A f = ∑ i, weight A i * f i := by
  have b : univ.filter (fun x => x ∈ A) = A := by ext; simp
  simp only [weight,ite_mul,zero_mul,← sum_filter,b,← mul_sum,over,mul_one,div_eq_inv_mul]

end

def choices {I : Type} (B : Fin k → Finset I) : Finset (Fin k → I) := Fintype.piFinset B

omit [Fintype I] [DecidableEq I] in
theorem in_choices {B : Fin k → Finset I} :
    a ∈ choices B ↔ ∀ i, a i ∈ B i := Fintype.mem_piFinset

omit [Fintype I] [DecidableEq I] in
theorem choices_nonempty {B : Fin k → Finset I} (h : ∀ i, (B i).Nonempty) :
    (choices B).Nonempty := by
  choose t ht using h
  exact ⟨t,in_choices.mpr ht⟩

def starts (s : ℝ) (n k : ℕ) (ω : Ω) (y : I → Point 3 n) :=
  choices fun i : Fin k => bucket s n ω y i.val

omit [DecidableEq I] in
theorem start_iff : a ∈ starts s n k ω y ↔
    ∀ i, classAt s n ω (y (a i)) = cycleAt s n ω i.val := by
  simp only [starts,in_choices,bucket,tally,mem_filter,mem_univ,true_and]


omit [DecidableEq I] in
theorem start_inj (h : a ∈ starts s n k ω y) : Injective a := by
  have t := start_iff.mp h
  have b (i : Fin k) : i.val < (loops s n ω).card := by
    by_contra! ge
    have z : classAt s n ω (y (a i)) ∈ loops s n ω := mem_image_of_mem _ (y (a i)).property
    rw [t i,cycleAt,entry_zero ge] at z
    exact not_nonempty_empty (cycle_nonempty z)
  intro i j e
  have u := (t i).symm.trans ((congrArg (classAt s n ω ∘ y) e).trans (t j))
  unfold cycleAt at u
  rw [entry_get (b i),entry_get (b j)] at u
  exact Fin.ext ((ranked_nodup _).getElem_inj_iff.mp u)

omit [DecidableEq I] in
theorem same_choices {x : I → Point 3 n}
    (h : ∀ i, classAt s n ω (x i) = classAt s n ω (y i)) (k : ℕ) :
    starts s n k ω x = starts s n k ω y := by
  ext t
  simp only [start_iff,h]


end ArcRoot

end PD3
