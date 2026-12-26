module

public import PD3.PhysicalShuffle
public import PD3.CycleCount

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Splice Two Ewens
namespace Marks
open Equiv.Perm
variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {S A : Finset I} {σ : Equiv.Perm I}

def kernel (σ : Equiv.Perm I) (i j : I) := ind (Same σ i j)

def moment (S : Finset I) (w : ℕ → ℝ) (σ : Equiv.Perm I) (y : I → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, w (orbitIn univ σ i).card * kernel σ i j * (y i * y j)

def Z (S : Finset I) (y : I → ℝ) := ∑ i ∈ S, y i ^ 2
def T (S : Finset I) (y : I → ℝ) := ∑ i ∈ S, y i

theorem order_mean (S : Finset I) (g : Equiv.Perm I → ℝ) :
    (shuffle S).E g =
      (∑ σ ∈ choices id S, g σ) / (Nat.factorial S.card:ℝ) := by
  rw [shuffle,Law.image_E,uniform_E,vol,Fintype.card_perm,Fintype.card_coe]
  congr 1
  refine sum_bij (fun σ _ => ofSubtype σ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ _
    rw [choices_mem,Fits,pile_id]
    exact ⟨fun i h => ofSubtype_apply_of_not_mem σ h,fun _ _ _ h => ⟨0,h⟩⟩
  · exact fun _ _ _ _ e => ofSubtype_injective e
  intro σ hs
  have y := (choices_mem.mp hs).1
  rw [pile_id] at y
  exact ⟨σ.subtypePerm y.stable,mem_univ _,ofSubtype_subtypePerm _
    (fun i m => by by_contra z; exact m (y _ z))⟩

theorem stable_mean (S : Finset I) (g : Equiv.Perm I → ℝ) (q : σ.support ≤ S) :
    (shuffle S).E (fun ρ => g (σ * ρ)) = (shuffle S).E g := by
  rw [← shuffle_left S q g,shuffle,Law.image_E,Law.image_E]
  refine Law.congr _ fun τ => ?_
  have h : (ofSubtype τ).support ≤ S :=
    fun x t => ((mem_support_ofSubtype x τ).mp t).choose
  rw [inside,ite_eq_left h]

theorem symmetric_mean (S : Finset I) (g : Equiv.Perm I → ℝ) (q : σ.support ≤ S) :
    (shuffle S).E (fun ρ => g (ρ * σ)) = (shuffle S).E g := by
  let τ := σ.subtypePerm (isInvariant_of_support_le q)
  have e : ofSubtype τ = σ := ofSubtype_subtypePerm _ (fun _ m => q (mem_support.mpr m))
  rw [shuffle,Law.image_E,Law.image_E,uniform_E,uniform_E]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro γ
  change g (ofSubtype γ * σ) = g (ofSubtype (γ * τ))
  rw [map_mul,e]

theorem kernel_toggle (σ : Equiv.Perm I) (d : i ≠ j) :
    kernel (σ * Equiv.swap i j) i j = 1 - kernel σ i j := by
  have c : Cut σ (σ * Equiv.swap i j) {i,j} i j 0 0 :=
    ⟨by simp,by simp,d,Nat.zero_le _,Nat.zero_le _,
      by simp,by simp,fun x a b => by
        change x ≠ i at a
        change x ≠ j at b
        rw [mul_apply,Equiv.swap_apply_of_ne_of_ne a b]⟩
  rw [kernel,kernel,toggles c]
  by_cases p : Same σ i j <;> simp [p]

theorem kernel_mean (a : i ∈ S) (b : j ∈ S) :
    (shuffle S).E (fun σ => kernel σ i j) = (1 + ind (i = j))/2 := by
  by_cases d : i = j
  · subst j
    have h (σ : Equiv.Perm I) : kernel σ i i = 1 := ind_true ⟨0,rfl⟩
    norm_num [h]
  have q : (Equiv.swap i j).support ≤ S := by rw [support_swap d]; exact insert_subset a (singleton_subset_iff.mpr b)
  have t := symmetric_mean S (fun σ => kernel σ i j) q
  simp only [kernel_toggle _ d,Law.sub,Law.const] at t
  rw [ind_false d]; linarith

omit [Fintype I] [DecidableEq I] in
theorem quad_sum (S : Finset I) (y : I → ℝ) (a b : ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, (a + b * ind (i = j)) * (y i * y j)) =
      a * T S y ^ 2 + b * Z S y := by
  simp only [add_mul,sum_add_distrib,← mul_sum,← sum_mul,T,Z,pow_two]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi]
  · simp
  intro j _ g
  simp [Ne.symm g]

theorem mean_moment (S : Finset I) (w : ℕ → ℝ) (y : I → ℝ) :
    (shuffle S).E (fun σ => moment S w σ y) =
    ∑ i ∈ S, ∑ j ∈ S,
      (shuffle S).E (fun σ => w (orbitIn univ σ i).card * kernel σ i j) * (y i * y j) := by
  simp only [moment,Law.sum,Law.mul_const]

/-- Exact normalization for every cardinality, including zero or one label. -/
theorem mean_energy (S : Finset I) (y : I → ℝ) :
    2 * (shuffle S).E (fun σ => moment S (fun _ => 1) σ y) = Z S y + T S y ^ 2 := by
  rw [mean_moment]
  have a := quad_sum S y 1 1
  simp only [one_mul] at a ⊢
  rw [add_comm,← a,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [kernel_mean hi hj]
  ring

end Marks

end PD3
