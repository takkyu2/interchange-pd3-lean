module

public import PD3.ChoosePins
public import PD3.CoupledBudget
public import PD3.MeanLoss

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Wind
open Current Canopy Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  (S : Schedule I X) (p : I → Law Bool) {q t m : ℝ}

open Real
variable {low d s : ℝ}

theorem count_cut {M x : ℝ} (_m : 0 ≤ M) (x₀ : 0 ≤ x) (A : Prop) :
    ind A * x^2 ≤ ind A * (2*M)^2 + 16*exp (-M) * exp (1*x) := by
  rcases le_total x (2*M) with b|b
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x₀ b _) (ind_mem A).1) (by positivity)
  refine le_add_of_nonneg_of_le (mul_nonneg (ind_mem A).1 (sq_nonneg _))
    ((mul_le_of_le_one_left (sq_nonneg _) (ind_mem A).2).trans ?_)
  have e : x ≤ 4*exp (x/4) := by linarith only [add_one_le_exp (x/4)]
  refine (pow_le_pow_left₀ x₀ e 2).trans ?_
  rw [mul_pow,← exp_nat_mul,mul_assoc,← exp_add,show (4:ℝ)^2 = 16 by norm_num]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by push_cast; linarith)) (by norm_num)

omit [DecidableEq X] in
theorem flag_mean (L : List (List I)) (l : ∀ i ∈ L, G.Sweep S.edge i)
    (o : S.order = L.flatten) (hq : 0 ≤ q) (hp : 0 < low)
    (hs : L.length*q ≤ s) (e : (G.edges.card:ℝ) ≤ 8*vol X) :
    2*((Fintype.card I:ℝ)*(q/low)) ≤ (32*s/low) * vol X := by
  have h : L.flatten.toFinset = univ := by
    rw [← o]
    exact eq_univ_of_forall fun i => List.mem_toFinset.mpr (S.all i)
  have k := Flags.total S L l (o ▸ S.nodup) (fun _ => 1)
  rw [h,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at k
  have u := mul_le_mul e hs (mul_nonneg (Nat.cast_nonneg _) hq) (by unfold vol; positivity)
  have w := mul_nonneg ((mul_nonneg (Nat.cast_nonneg _) hq).trans hs) (show 0 ≤ vol X by unfold vol; positivity)
  rw [k]
  field_simp
  linarith only [u,w]

theorem flag_tail (A : (I → Bool) → Prop) (hq : 0 ≤ q) (hp : 0 < low) (k : q ≤ low)
    {M V : ℝ} (m : 0 ≤ M) (e : 2*((Fintype.card I:ℝ)*(q/low)) ≤ M - V) :
    (Flags.marks I q low).E (fun h => ind (A h) * (Flags.count univ h:ℝ)^2) ≤
      (Flags.marks I q low).prob A * (2*M)^2 + 16 * exp (-V) := by
  let μ := Flags.marks I q low
  have a := div_nonneg hq hp.le
  have b := (div_le_one hp).mpr k
  have d : μ.E (fun h => exp (1*(Flags.count univ h:ℝ))) ≤ exp (M-V) := by
    apply (Flags.mgf_le a b univ 1).trans
    rw [card_univ,exp_le_exp]
    have y : exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
    linarith only [e,mul_le_mul_of_nonneg_left y (mul_nonneg (Nat.cast_nonneg (Fintype.card I)) a)]
  refine (μ.mono (fun h => count_cut m (Nat.cast_nonneg (Flags.count univ h)) (A h))).trans ?_
  rw [Law.add,Law.mul_const,Law.const_mul]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left d (by positivity)).trans_eq (by
    rw [mul_assoc,← exp_add,show -M + (M-V) = -V by ring])

end Wind
end Gap


end PD3
