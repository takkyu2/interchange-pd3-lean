module

public import PD3.CoarseRelabel

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

def combo (u v w : ℝ) (i j a b : I) :=
  u + v*(ind (i=a)+ind (i=b)+ind (j=a)+ind (j=b)) +
    w*(ind (i=a)*ind (j=b) + ind (i=b)*ind (j=a))

omit [Fintype I] [DecidableEq I] in
theorem combo_left (u v w : ℝ) (i j a b : I) :
    combo u v w i j a b = combo u v w j i a b := by unfold combo;ring

omit [Fintype I] [DecidableEq I] in
theorem combo_right (u v w : ℝ) (i j a b : I) :
    combo u v w i j a b = combo u v w i j b a := by unfold combo;ring

variable {F : Fourth I}

theorem Sym.combo_form (h : Sym U F) (d : 0 ≤ p) (g : OffBound U F p) :
    ∃ u v w : ℝ, |u| ≤ p ∧ |v| ≤ 2*p ∧ |w| ≤ 4*p ∧
    ∀ i ∈ U, ∀ j ∈ U, ∀ a ∈ U, ∀ b ∈ U, i ≠ j → a ≠ b → F i j a b = combo u v w i j a b := by
  obtain ⟨c,t,f⟩ := h.four d g
  obtain ⟨r,y,e⟩ := h.three d g
  obtain ⟨s,l,x⟩ := h.two d g
  let Q : Fourth I := combo c (r-c) (s-2*r+c)
  refine ⟨c,r-c,s-2*r+c,t,?_,?_,?_⟩
  · rw [abs_le] at y t ⊢
    constructor <;> linarith
  · rw [abs_le] at y t l ⊢
    constructor <;> linarith
  have first {i j a : I} (hi : i ∈ U) (hj : j ∈ U) (ha : a ∈ U) (u : i ≠ j) (v : i ≠ a) :
      F i j i a = Q i j i a := by
    by_cases b : j = a
    · subst a
      rw [x i hi j hj u]
      simp only [Q,combo,ind_true trivial,ind_false u,ind_false u.symm]
      ring
    rw [e i j a ⟨hi,hj,ha,u,v,b⟩]
    simp only [Q,combo,ind_true trivial,ind_false u.symm,ind_false v,ind_false b]
    ring
  intro i hi j hj a ha b hb u v
  by_cases w : i = a
  · subst a
    exact first hi hj hb u v
  by_cases z : j = a
  · subst a
    rw [h.1,combo_left]
    exact first hj hi hb u.symm v
  by_cases m : i = b
  · subst b
    rw [h.2.1,combo_right]
    exact first hi hj ha u w
  by_cases n : j = b
  · subst b
    rw [h.1,h.2.1,combo_left,combo_right]
    exact first hj hi ha u.symm z
  rw [f i j a b ⟨hi,hj,ha,hb,u,w,z,m,n,v⟩]
  simp [combo,ind_false w,ind_false z,ind_false m,ind_false n]

def sideSum (U : Finset I) (G : I → I → ℝ) (i : I) := ∑ j ∈ U, G i j

omit [Fintype I] [DecidableEq I] in
theorem column (U : Finset I) {G : I → I → ℝ} (h : ∀ i j, G i j = G j i) (i : I) :
    ∑ j ∈ U, G j i = sideSum U G i :=
  sum_congr rfl fun _ _ => h ..

omit [Fintype I] [DecidableEq I] in
theorem combo_pair (u v w : ℝ) (hi : i ∈ U) (hj : j ∈ U) {G : I → I → ℝ}
    (h : ∀ i j, G i j = G j i) :
    ∑ a ∈ U, ∑ b ∈ U, combo u v w i j a b * G a b =
      u*(∑ a ∈ U, sideSum U G a) + v*2*(sideSum U G i + sideSum U G j) + w*2*G i j := by
  simp only [combo,add_mul,mul_assoc,sum_add_distrib,← mul_sum,sum_ind_entry hi,sum_ind_entry hj]
  rw [column U h i,column U h j,h j i]
  unfold sideSum
  ring

def product (U : Finset I) (F : Fourth I) (G : I → I → ℝ) :=
  ∑ i ∈ U, ∑ j ∈ U, (∑ a ∈ U, ∑ b ∈ U, F i j a b * G a b) * G i j

omit [Fintype I] [DecidableEq I] in
theorem combo_eval (U : Finset I) (u v w : ℝ) {G : I → I → ℝ} (h : ∀ i j, G i j = G j i) :
    product U (combo u v w) G = u*(∑ i ∈ U, sideSum U G i)^2 +
      v*4*(∑ i ∈ U, sideSum U G i ^ 2) + w*2*(∑ i ∈ U, ∑ j ∈ U, G i j ^ 2) := by
  have b : ∑ i ∈ U, ∑ j ∈ U, sideSum U G j * G i j =
      ∑ j ∈ U, sideSum U G j ^ 2 := by
    rw [sum_comm]
    simp only [← mul_sum,column U h,pow_two]

  unfold product
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
    congrArg (· * G i j) (combo_pair u v w hi hj h)]
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,← pow_two]
  rw [b]
  unfold sideSum
  ring_nf

end Coarse
end Marks

end PD3
