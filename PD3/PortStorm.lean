module

public import PD3.PortGlobal

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Current Wind
variable {S : Schedule I X} {f : I → ℝ} {q t s M : ℝ}

omit [DecidableEq X] [DecidableEq I] in
theorem sum_raised [Nonempty X] (S : Schedule I X) (w : I → Bool) (u v : ℕ) :
    (sumW S w u)^v ≤ vol X^v * sumW S w (u*v) := by
  obtain ⟨x,_,e⟩ := exists_max_image univ (fun y => weight S w y ^ u) univ_nonempty
  have g : sumW S w u ≤ vol X * weight S w x ^ u := by
    simpa only [sum_const,nsmul_eq_mul,card_univ,vol,sumW] using (sum_le_sum e)
  refine (pow_le_pow_left₀ (by unfold sumW weight; positivity) g v).trans ?_
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun y => weight S w y ^ (u*v)) (fun _ _ => by unfold weight; positivity)
    (mem_univ x)) (by unfold vol; positivity)

def stormCost (s p : ℝ) := (2+8/p)^2 * clockCost s p 12

theorem storm_moment [Nonempty X] (M : ℝ) (hq : 0 ≤ q) (hp : 0 < p) (b : q ≤ p)
    (c : p ≤ 1/2) (a : ∀ i, |f i| ≤ 1)
    (cap : ∀ x, (Flags.incident S x).card*(q/p) ≤ 8*s/p) :
    (experiment I X M q p).E (fun o => referenceMean S f p o ^ 2) ≤
      stormCost s p * (vol X)^7 := by
  let μ := experiment I X M q p
  have r : μ.E (fun o => referenceMean S f p o ^ 2) ≤
      μ.E (fun o => (2+8/p)^2 * (vol X^6 * sumW S o.2.1 12)) := by
    refine μ.mono_on fun o e => ?_
    refine (pow_le_pow_left₀ (reference_nn (S := S) (a := f) (p := p) o)
      (cubic_reference S hp c a o (supported e)) 2).trans ?_
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left (sum_raised S _ 2 6) (sq_nonneg _)
  rw [Law.const_mul,Law.const_mul] at r
  exact (r.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (moment_sum M hq hp b cap 12) (by positivity)) (sq_nonneg _))).trans_eq
    (by unfold stormCost; ring)

theorem outside_cost {Y : Type} [Fintype Y] (μ : Law Y) {g f : Y → ℝ} {P : Y → Prop}
    (a : ∀ o, 0 ≤ g o) (w : ∀ o, 0 < μ.mass o → P o → f o ≤ g o)
    (h : μ.prob (fun o => ¬ P o) ≤ t) (v : μ.E (fun o => f o ^ 2) ≤ s) (e : t*s ≤ 1) :
    μ.E f ≤ μ.E g + 1 := by
  let l := fun o => ind (¬ P o) * f o
  have u : μ.E f ≤ μ.E (fun o => g o + l o) := by
    refine μ.mono_on fun o b => ?_
    by_cases y : P o
    · simpa [l,y,ind] using w o b y
    simpa [l,y,ind] using a o
  rw [Law.add] at u
  refine u.trans (add_le_add le_rfl ?_)
  have k : μ.prob (fun o => ¬ P o) * μ.E (fun o => f o ^ 2) ≤ 1 :=
    (mul_le_mul h v (μ.nonneg_E fun _ => sq_nonneg _) ((μ.nonneg_E
      (fun o => (ind_mem (¬ P o)).1)).trans h)).trans e
  have j : (μ.E l)^2 ≤ 1 := by
    apply le_trans _ k
    unfold Law.prob Law.E
    refine Probe.weighted_cauchy _ _ _ _
      (fun i => mul_nonneg (μ.nonneg i) (ind_mem _).1)
      (fun i => mul_nonneg (μ.nonneg i) (sq_nonneg _)) ?_
    intro i _
    by_cases b : P i <;> simp [l,b,ind]
    nlinarith [sq_nonneg (μ.mass i * f i)]
  nlinarith


theorem storm_small (B r : ℕ) (s p : ℝ) :
    ∀ᶠ n in atTop, missed B r n * (stormCost s p * V n ^ 7) ≤ 1 := by
  filter_upwards [((missed_rapid B r).prod ((mod_const (stormCost s p)).mul
    (mod_volume.pow 7))) 0] with n h
  rw [pow_zero,mul_one] at h
  rw [mul_comm]
  exact (le_abs_self _).trans h


end Conduct
end Gap

end PD3
