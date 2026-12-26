module

public import PD3.PermCF
public import PD3.OrderEnergy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3


namespace Stein
open Equiv Real
variable {I A : Type} [DecidableEq I] [Fintype A]
  {S B C : Finset I} {h : A → Finset I} {G : A → A → ℝ} {w : A → I → ℝ}
  {δ M : ℝ}

def mask (S B : Finset I) (i : S) := ind ((i:I) ∈ B)
def shareOf (S B : Finset I) := (B.card:ℝ) / S.card

omit [DecidableEq I] in
theorem mask_sum (h : B ⊆ S) (f : I → ℝ) :
    ∑ i : S, mask S B i * f i = ∑ i ∈ B, f i := by
  unfold mask
  rw [sum_coe_sort S (fun i => ind (i ∈ B)*f i),← sum_subset h
    (f := fun i => ind (i ∈ B)*f i) (by intro k _ u; rw [ind_false u,zero_mul])]
  exact sum_congr rfl fun i hi => by rw [ind_true hi,one_mul]

omit [DecidableEq I] in
theorem count_mask (h : B ⊆ S) : ∑ i : S, mask S B i = (B.card:ℝ) := by
  simpa using mask_sum h (fun _ => 1)

theorem mask_gram (a : B ⊆ S) (C : Finset I) :
    gram (mask S B) (mask S C) = ((B ∩ C).card:ℝ) := by
  rw [← count_mask (inter_subset_left.trans a)]
  refine sum_congr rfl fun i _ => ?_
  simp only [mask,ind,mem_inter]
  split_ifs <;> simp_all

theorem mask_kernel (a : B ⊆ S) (b : C ⊆ S) :
    kernel (mask S B) (mask S C) = shareOf S (B ∩ C) - shareOf S B * shareOf S C := by
  rw [kernel,gram_center,mask_gram a,ave,count_mask a,count_mask b,vol,Fintype.card_coe]
  unfold shareOf
  rw [sub_div,mul_div_assoc]

def blockVar (S : Finset I) (h : A → Finset I) (G : A → A → ℝ) :=
  ∑ i, ∑ j, (shareOf S (h i ∩ h j) - shareOf S (h i)*shareOf S (h j)) * G i j

theorem mask_form (a : ∀ i, h i ⊆ S) (G : A → A → ℝ) :
    quadratic (fun i => mask S (h i)) G = blockVar S h G := by
  unfold quadratic blockVar
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mask_kernel (a i) (a j)]

def assigned (h : A → Finset I) (w : A → I → ℝ) (σ : Perm I) :=
  ∑ a, ∑ i ∈ h a, w a (σ i)

theorem fluct_mask (a : ∀ i, h i ⊆ S) (w : A → I → ℝ) (σ : Perm S) :
    fluct (fun i => mask S (h i)) (fun j x => w j x.val) σ =
      assigned h w (Perm.ofSubtype σ) := by
  unfold fluct assigned
  refine sum_congr rfl fun k _ => ?_
  rw [← mask_sum (a k)]
  exact sum_congr rfl fun i _ => by rw [Perm.ofSubtype_apply_coe]


theorem block_characteristic [Fintype I] (p : 2 ≤ (S.card:ℝ))
    (wd : 1/((S.card:ℝ)-1) ≤ δ) (d : δ ≤ 1)
    (a : ∀ i, h i ⊆ S) (b : ∀ i j, |G i j| ≤ M) (b₀ : 0 ≤ M)
    (e : ∀ i j, |(∑ k ∈ S, w i k * w j k) - G i j| ≤ δ)
    (t : ∀ k, |∑ i ∈ S, w k i| ≤ δ)
    (m : ∀ k i, i ∈ S → |w k i| ≤ δ) (x : ℝ) :
    |(Marks.shuffle S).E (fun σ => cos (assigned h w σ + x)) - damp (blockVar S h G) * cos x| ≤
      fee A M * δ := by
  let U (i : A) := mask S (h i)
  let W (i : A) (k : S) := w i k.val
  have q (i : A) (k : S) : |U i k| ≤ 1 := by
    unfold U mask
    rw [abs_of_nonneg (ind_mem _).1]; exact (ind_mem _).2
  have r (i j) : |gram (W i) (W j) - G i j| ≤ δ := by
    simpa only [gram,W,sum_coe_sort S (fun k => w i k * w j k)] using e i j
  have v (i) : |∑ k, W i k| ≤ δ := by
    simpa only [W,sum_coe_sort S (w i)] using t i
  have y := characteristic (by simpa only [vol,Fintype.card_coe] using p)
    (by simpa only [vol,Fintype.card_coe] using wd) d q b b₀ r v (fun k i => m k i i.property) x
  unfold U W at y
  simp only [mask_form a,fluct_mask a] at y
  rw [Marks.shuffle,Law.image_E]
  exact y


end Stein

end PD3
