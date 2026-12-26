module

public import PD3.WeightedAvoid

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap
namespace Wind
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (S : Schedule I X) (p : I → Law Bool)
  {A U : Finset X} {x : X} {M : ℕ} {w : I → Bool}
  {G : Ground X} {N B J j R r d t : ℕ} (Z : Chart 3 N G)
  {K low q s δ : ℝ} {l tail : List I}


abbrev bases (N : ℕ) := ↥(cube (0 : Coord 3) (N/3))
instance (N : ℕ) : Nonempty (bases N) :=
  ⟨⟨0,in_cube.mpr (by intro i; simp; omega)⟩⟩

include Z in
omit [DecidableEq X] in
theorem bases_size : vol X ≤ 8*vol (bases N) := by
  have c : N ≤ 2*(2*(N/3)+1) := by omega
  have h := Nat.pow_le_pow_left c 3
  rw [mul_pow,show 2^3 = 8 by decide] at h
  unfold vol bases
  rw [Fintype.card_coe,cube_card,Z.volume]
  exact_mod_cast h

theorem thin_void (D : Finset X) (d : ℕ)
    (b : (D.card:ℝ) * ((2*d+1:ℕ):ℝ) ≤ vol X/16) (n : 0 < N) :
    1/2 ≤ (uniform (bases N)).prob (fun u => Disjoint D (ray Z u.val d)) := by
  let μ := uniform (bases N)
  let f (i : ℕ) (u : bases N) := Z.proj (axis i + u.val)
  let p (i : ℕ) := univ.filter (fun u => f i u ∈ D)
  have h (i : ℕ) : μ.prob (fun u => f i u ∈ D) ≤ D.card / vol (bases N) := by
    have inj : Injective (f i) := by
      intro u v e
      have t := ((in_cube.mp u.2).symm.tri (in_cube.mp v.2)).translate (axis i)
      rw [add_comm u.val,add_comm v.val] at t
      exact Subtype.ext (add_left_cancel (Z.short (show N/3+N/3<N by omega) t e))
    have a : (p i).card ≤ D.card := by
      rw [← card_image_of_injective _ inj]
      exact card_le_card (image_subset_iff.mpr (fun y hy => (mem_filter.mp hy).2))
    have u (y : bases N) : ind (f i y ∈ D) = ind (y ∈ p i) := by simp [p]
    rw [Law.prob,show μ = uniform (bases N) from rfl,uniform_E]
    simp only [u,sum_ind]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr a) (vol_pos _).le
  have s := μ.prob_le_sum (range (2*d+1)) (fun i u => f i u ∈ D)
    (A := fun u => ¬ Disjoint D (ray Z u.val d)) (by
      intro u g
      obtain ⟨y,a,z⟩ := not_disjoint_iff.mp g
      obtain ⟨i,l,rfl⟩ := mem_image.mp z
      exact ⟨i,l,a⟩)
  have j := s.trans (sum_le_sum fun i _ => h i)
  rw [sum_const,nsmul_eq_mul,card_range,← mul_div_assoc] at j
  have g := j.trans ((div_le_iff₀ (vol_pos _)).mpr (by
    linarith only [b,bases_size Z]) : _ ≤ (1:ℝ)/2)
  have nn (P : Prop) : ind (¬P) = 1-ind P := by by_cases a : P <;> simp [a]
  simp only [Law.prob,nn,Law.sub,Law.const,μ] at g
  unfold Law.prob
  linarith only [g]


variable [Nonempty X] {m : ℝ}

theorem thin_mixed (hm : 0 ≤ m) (hv : m ≤ vol X)
    (b : (M:ℝ) * ((2*d+1:ℕ):ℝ) ≤ vol X/16) (n : 0 < N) (u : (M:ℝ)*m ≤ vol X/2)
    (D : Finset X) (P : Prop) :
    1/4 * ind (P ∧ D.card ≤ M) ≤
      (uniform (bases N)).E (fun y => (chooseSet X (m/vol X)).E (fun A =>
        ind (P ∧ Disjoint D (ray Z y.val d ∪ A)))) := by
  by_cases e : P ∧ D.card ≤ M
  · have l : (D.card:ℝ) ≤ M := Nat.cast_le.mpr e.2
    have i := thin_void Z D d ((mul_le_mul_of_nonneg_right l (by positivity)).trans b) n
    have j := independent_void D m hm hv ((mul_le_mul_of_nonneg_right l hm).trans u)
    have c := mul_le_mul i j (by norm_num) ((show (0:ℝ) ≤ 1/2 by norm_num).trans i)
    simp only [Law.prob] at c
    rw [ind_true e,mul_one]
    simp only [disjoint_union_right,e.1,true_and,ind_and,Law.const_mul,Law.mul_const]
    linarith only [c]
  rw [ind_false e,mul_zero]
  exact Law.nonneg_E _ fun y => Law.nonneg_E _ fun _ => (ind_mem _).1


end Wind
end Gap

end PD3
