module

public import PD3.ShuffleCross
public import PD3.PermMask

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace MaxBlock
open Marks Blocks Equiv
variable {I : Type} [Fintype I] [DecidableEq I] {S A B C : Finset I}
  {w : I → ℝ} {σ τ : Perm I} {f : Perm I → ℝ} {i j : I} {ε : ℝ}

variable {F : Finset (Finset I)}

open Stein
variable {R V₀ U : ℝ}

def adjusted (S : Finset I) (w : I → ℝ) (i : I) :=
  w i - ave (fun j : S => w j)

def table (S A : Finset I) (w : I → ℝ) :=
  array (fun _ : Unit => mask S A) (fun _ j => w j.val)

omit [Fintype I] [DecidableEq I] in
theorem adjusted_sum (S : Finset I) (w : I → ℝ) :
    ∑ i ∈ S, adjusted S w i = 0 := by
  rw [← sum_coe_sort S (adjusted S w)]
  exact sum_center (fun i : S => w i.val)

omit [Fintype I] [DecidableEq I] in
theorem adjusted_pay (S A : Finset I) (w : I → ℝ) (σ : Perm I) :
    pay (adjusted S w) A σ = pay w A σ - shareOf S A * T S w := by
  unfold pay adjusted ave shareOf T vol
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Fintype.card_coe,sum_coe_sort S w]
  ring

omit [Fintype I] in
theorem score_pay (a : A ⊆ S) (w : I → ℝ) (σ : Perm S) :
    Stein.score (table S A w) σ = pay (adjusted S w) A (Perm.ofSubtype σ) := by
  have z : ∑ i : S, adjusted S w (σ i).val = 0 := by
    rw [Equiv.sum_comp σ (fun j : S => adjusted S w j.val),sum_coe_sort S (adjusted S w),
      adjusted_sum]
  unfold Stein.score table array pay
  simp only [Fintype.sum_unique]
  change (∑ i, (mask S A i - ave (mask S A)) * adjusted S w (σ i).val) = _
  rw [show ∑ i, (mask S A i - ave (mask S A)) * adjusted S w (σ i).val =
      ∑ i, mask S A i * adjusted S w (σ i).val by
        simp only [sub_mul,sum_sub_distrib,← mul_sum,z,mul_zero,sub_zero]]
  rw [← mask_sum a]
  exact sum_congr rfl fun i _ => by rw [Perm.ofSubtype_apply_coe]

omit [Fintype I] [DecidableEq I] in
theorem sample_diag (q : 2 ≤ (S.card:ℝ)) (w : I → ℝ) :
    sampleGram (fun i : S => w i.val) (fun i => w i.val) ≤ 2 * Z S w := by
  let v := fun i : S => w i.val
  have b : 0 ≤ gram (center v) (center v) :=
    sum_nonneg fun i _ => mul_self_nonneg _
  have k : gram v v = Z S w := by
    simp only [gram,Z,v,pow_two,sum_coe_sort S (fun i => w i * w i)]
  have t : gram (center v) (center v) ≤ Z S w := by
    rw [gram_center,k,← ave_sum v]
    exact sub_le_self _ (by rw [mul_left_comm]; exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _))
  have e : vol S/(vol S-1) ≤ 2 := by
    rw [vol,Fintype.card_coe]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  exact mul_le_mul e t b (by norm_num)

omit [Fintype I] in
theorem table_var (q : 2 ≤ (S.card:ℝ)) (a : A ⊆ S) (w : I → ℝ) :
    second (table S A w) ≤ shareOf S A * (2 * Z S w) := by
  have p : 1 < vol S := by rw [vol,Fintype.card_coe]; linarith
  rw [table,array_second p]
  simp only [quadratic,Fintype.sum_unique,mask_kernel a a,inter_self]
  have d : 0 ≤ shareOf S A := by unfold shareOf; positivity
  have z : 0 ≤ sampleGram (fun i : S => w i.val) (fun i => w i.val) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr p.le))
      (sum_nonneg fun _ _ => mul_self_nonneg _)
  exact mul_le_mul (sub_le_self _ (mul_self_nonneg _)) (sample_diag q w) z d


theorem pay_fourth (q : 2 ≤ (S.card:ℝ)) (a : A ⊆ S)
    (h : ∀ i ∈ S, |w i| ≤ R) (c : shareOf S A * (2 * Z S w) ≤ V₀) :
    (shuffle S).E (fun σ => pay (adjusted S w) A σ ^ 4) ≤
      V₀ * (6*V₀ + 624*(4*R)^2) := by
  have b : ∀ i j, |table S A w i j| ≤ 4*R := by
    have v : vol Unit = 1 := by simp [vol]
    intro i j
    refine (array_bound (u := fun _ : Unit => mask S A)
      (w := fun _ k => w k.val) ?_ (fun _ k => h k k.property) i j).trans_eq ?_
    · intro _ k
      unfold mask; rw [abs_of_nonneg (ind_mem _).1]; exact (ind_mem _).2
    rw [v,one_mul]
  have x := (table_var q a w).trans c
  have y := second_nn (table S A w)
  rw [shuffle,Law.image_E]
  simp_rw [← score_pay a]
  exact (fourth b (array_sum _ _)).trans (mul_le_mul x
    (add_le_add (mul_le_mul_of_nonneg_left x (by norm_num)) le_rfl)
    (by positivity) (y.trans x))


def maxCost (U : ℝ) := 32 * ((6*U) * (6*(6*U)+624*16))

theorem maxCost_nn (e : 0 ≤ U) : 0 ≤ maxCost U := by unfold maxCost; positivity

theorem max_price {D : ℝ} (v : 6 ≤ D) (q : D ≤ (S.card:ℝ))
    (a : A ⊆ S) (c : shareOf S A ≤ 3/D)
    (n : nested F) (b : ∀ B ∈ F, B ⊆ A) (p : 0 < ε)
    (h : ∀ i ∈ S, |w i| ≤ 1/D) (z : Z S w ≤ U) :
    (shuffle S).E (fun σ => ind (crosses F (adjusted S w) ε σ)) ≤
      maxCost U / D^2 / ε^4 := by
  have d : 0 < D := by linarith
  have s := d.trans_le q
  have p₀ : 0 ≤ Z S w := sum_nonneg fun _ _ => sq_nonneg _
  have u := p₀.trans z
  have g := (div_le_iff₀ s).mp c
  have e : 2 * (A.card:ℝ) ≤ S.card := by
    have t := (div_le_iff₀ d).mpr (show 3 ≤ (1/2:ℝ) * D by linarith)
    linarith only [g,mul_le_mul_of_nonneg_right t s.le]
  have j : shareOf S A * (2 * Z S w) ≤ (6*U)/D := by
    refine (mul_le_mul c (mul_le_mul_of_nonneg_left z (by norm_num))
      (by positivity) (by positivity)).trans_eq ?_
    ring
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine (maximal (adjusted_sum S w) a s e n b p.le).trans
    ((mul_le_mul_of_nonneg_left (pay_fourth (by linarith) a h j) (by norm_num)).trans ?_)
  have k : (4*(1/D))^2 ≤ 16/D := by
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left k (by norm_num))) (by positivity))
      (by norm_num)).trans_eq ?_
  unfold maxCost; ring

end MaxBlock

end PD3
