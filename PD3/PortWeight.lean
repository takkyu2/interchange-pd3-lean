module

public import PD3.PortFog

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

open Alarm (separated_subset split_events sparse_part)
variable {S : Schedule I X} {F : (I → Bool) → Finset X} {q t K d s M : ℝ}
  {l m : List I} (P : I → Law Bool)

open Current Wind Real

def clockCost (s p : ℝ) (k : ℕ) :=
  exp (k*2) * exp ((8*s/p)*(exp k-1))

theorem cost_positive (s p : ℝ) (k : ℕ) : 0 < clockCost s p k := by
  unfold clockCost
  positivity

omit [DecidableEq X] [Fintype X] in
theorem incident_cap (hq : 0 ≤ q) (hp : 0 < p)
    (D : List (List I)) (g : ∀ l ∈ D, G.Sweep S.edge l)
    (o : S.order = D.flatten) (hs : D.length*q ≤ s) (x : X) :
    (Flags.incident S x).card*(q/p) ≤ 8*s/p := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp.le
  have t : ((Flags.incident S x).card:ℝ) ≤ D.length*8 := by exact_mod_cast Flags.per_site S D g o x
  linarith only [hs,mul_le_mul_of_nonneg_right t hq]

omit [DecidableEq X] [Fintype X] in
theorem count_moment (hq : 0 ≤ q) (hp : 0 < p) (b : q ≤ p)
    (cap : ∀ x, (Flags.incident S x).card*(q/p) ≤ 8*s/p) (k : ℕ) (x : X) :
    (Flags.marks I q p).E (fun h => weight S h x ^ k) ≤ clockCost s p k := by
  let F := Flags.incident S x
  have g (h) : weight S h x ^ k ≤ exp (k*2) * exp (k*(Flags.count F h:ℝ)) := by
    have w := add_one_le_exp (weight S h x)
    have z : 0 ≤ weight S h x := zero_le_one.trans (one_weight ..)
    refine (pow_le_pow_left₀ z (by linarith : weight S h x ≤ exp (weight S h x)) _).trans_eq ?_
    rw [← exp_nat_mul,weight,mul_add,exp_add]
  refine ((Flags.marks I q p).mono g).trans ?_
  rw [Law.const_mul]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (Flags.mgf_le (div_nonneg hq hp.le) ((div_le_one hp).mpr b) F k).trans
  rw [exp_le_exp]
  exact mul_le_mul_of_nonneg_right (cap x)
    (sub_nonneg.mpr (one_le_exp_iff.mpr (Nat.cast_nonneg k)))

theorem candidate_law (M q p : ℝ) (f : (I → Bool) → ℝ) :
    (experiment I X M q p).E (fun o => f o.2.1) = (Flags.marks I q p).E f := by
  simp only [experiment,Law.pair_E,flags_E,Law.const]

theorem moment_sum (M : ℝ) (hq : 0 ≤ q) (hp : 0 < p) (b : q ≤ p)
    (cap : ∀ x, (Flags.incident S x).card*(q/p) ≤ 8*s/p) (k : ℕ) :
    (experiment I X M q p).E (fun o => sumW S o.2.1 k) ≤ vol X * clockCost s p k := by
  rw [candidate_law M q p (fun h => sumW S h k)]
  simp only [sumW,Law.sum]
  refine (sum_le_sum (s := univ) fun x _ => count_moment hq hp b cap k x).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,vol]


theorem cap_event (M : ℝ) (hq : 0 ≤ q) (hp : 0 < p) (b : q ≤ p)
    (cap : ∀ x, (Flags.incident S x).card*(q/p) ≤ 8*s/p) (u : 4*(8*s/p) ≤ t) :
    (experiment I X M q p).prob (fun o => ¬∀ x, weight S o.2.1 x ≤ 2+t) ≤
        vol X * exp (-t/2) := by
  rw [Law.prob,candidate_law M q p (fun h => ind (¬∀ x, weight S h x ≤ 2+t))]
  let μ := Flags.marks I q p
  refine (μ.prob_le_sum univ (fun x h => t < (Flags.count (Flags.incident S x) h:ℝ))
    (fun h (e : ¬∀ x, weight S h x ≤ 2+t) => ?_)).trans ?_
  · push Not at e
    obtain ⟨x,w⟩ := e
    exact ⟨x,mem_univ _,lt_of_add_lt_add_left w⟩
  refine (sum_le_sum fun x _ => Flags.too_many (div_nonneg hq hp.le)
    ((div_le_one hp).mpr b) _ ((mul_le_mul_of_nonneg_left (cap x) (by norm_num : (0:ℝ) ≤ 4)).trans u)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,vol]

theorem act_moment (M : ℝ) (hq : 0 ≤ q) (hp : 0 < p) (b : q ≤ p)
    (cap : ∀ x, (Flags.incident S x).card*(q/p) ≤ 8*s/p) (k : ℕ) :
    (experiment I X M q p).E (fun o => sumW S o.2.2 k) ≤ vol X * clockCost s p k := by
  refine le_trans ((experiment I X M q p).mono_on ?_) (moment_sum M hq hp b cap k)
  intro o e
  refine sum_le_sum fun x _ => pow_le_pow_left₀
    (zero_le_one.trans (one_weight S o.2.2 x)) (add_le_add le_rfl (Nat.cast_le.mpr (card_le_card ?_))) _
  intro i hi
  obtain ⟨f,c⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨f,Flags.status (p := p) (supported e) c⟩


end Conduct
end Gap

end PD3
