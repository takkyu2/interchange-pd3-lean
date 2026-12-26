module

public import PD3.TwoStarts
public import PD3.LongSample

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Two
variable {s : ℝ} {n : ℕ}

def imbalance (n m : ℕ) (π : Loc → Loc) :=
  avg (fun x y : Point 3 n => charge π m x.val y.val)

def bias (s : ℝ) (n m : ℕ) :=
  ∫ ω : Ω, imbalance n m (box s n ω) ∂law 3 s

theorem imbalance_bound (n m : ℕ) (π : Loc → Loc) :
    |imbalance n m π| ≤ 1 :=
  avg_abs _ (fun _ _ => charge_bound _ _ _ _)

theorem imbalance_int (s : ℝ) (n m : ℕ) :
    Integrable (fun ω : Ω => imbalance n m (box s n ω)) (law 3 s) := by
  have h : Measurable (fun ω : Ω => imbalance n m (box s n ω)) :=
    fun U _ => measurable_event s n (fun π => imbalance n m π ∈ U)
  exact (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]; exact imbalance_bound ..)

theorem mean_long (π : Loc → Loc) (m : ℕ) :
    (uniform (Point 3 n)).E (fun x => ind (Long π x.val m)) =
      longFraction n π m := by
  rw [uniform_E,longFraction,vol,Fintype.card_coe,
    Finset.sum_coe_sort (sites 3 n) (fun x => ind (Long π x m))]
  congr 1
  simp [ind]

theorem both_long (π : Loc → Loc) (m : ℕ) :
    ((uniform (Point 3 n)).pair (uniform (Point 3 n))).prob
      (fun z => Long π z.1.val m ∧ Long π z.2.val m) =
      longFraction n π m ^ 2 := by
  rw [Law.prob,Law.pair_E]
  simp only [ind_and,Law.const_mul,Law.mul_const,mean_long,pow_two]

theorem root_estimate (s : ℝ) (n m : ℕ) (ω : Ω) :
    |2*pairMass (sites 3 n) (box s n ω) - longFraction n (box s n ω) m ^ 2 -
      imbalance n m (box s n ω)| ≤ 4*((m:ℝ)+1)/V n := by
  have e := Two.compare (fun x : Point 3 n => x.val) Subtype.val_injective (box_inj s n ω) m
  have j := two_uniform s n ω
  dsimp only at j
  rw [Law.prob,Law.pair_E] at j
  have b (x y : Point 3 n) : (y.val ∈ orbitIn (sites 3 n) (box s n ω) x.val) ↔
      Same (box s n ω) x.val y.val := by rw [orbitIn,mem_filter,and_iff_right y.property]; rfl
  simp only [b] at j
  rw [mean_long,vol_eq] at e
  rw [← j]
  exact e

theorem bias_bound (s : ℝ) (n m : ℕ) :
    |2*pairProb 3 s n - (∫ ω : Ω, longFraction n (box s n ω) m ^ 2 ∂law 3 s) -
      bias s n m| ≤ 4*((m:ℝ)+1)/V n := by
  let f := fun ω : Ω => 2*pairMass (sites 3 n) (box s n ω) -
    longFraction n (box s n ω) m ^ 2 - imbalance n m (box s n ω)
  have e := (pair_integrable 3 n s).const_mul 2
  have h := (long_square s n m).1
  have v := imbalance_int s n m
  have i : Integrable f (law 3 s) := (e.sub h).sub v
  have k : |∫ ω, f ω ∂law 3 s| ≤ 4*((m:ℝ)+1)/V n := by
    refine (abs_integral_le_integral_abs).trans ((integral_mono i.abs
      (integrable_const _) (root_estimate s n m)).trans_eq ?_)
    simp
  unfold f at k
  rw [integral_sub (f := fun ω => 2*pairMass (sites 3 n) (box s n ω) -
      longFraction n (box s n ω) m ^ 2) (e.sub h) v,integral_sub e h,integral_const_mul] at k
  exact k

theorem pair_bias_iff (hs : 0 < s) {M : ℕ → ℕ} (v : Tendsto M atTop atTop)
    (h : Tendsto (fun n => (M n:ℝ)/V n) atTop (𝓝 0))
    (t : Tendsto (fun n => torusTail 3 s (M n) n) atTop (𝓝 (theta 3 s))) :
    PairLimit s ↔ Tendsto (fun n => bias s n (M n)) atTop (𝓝 0) := by
  let S := fun n => ∫ ω : Ω, longFraction n (box s n ω) (M n) ^ 2 ∂law 3 s
  have l := sample_second hs v t
  have b : Tendsto (fun n => 2*pairProb 3 s n - S n - bias s n (M n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => bias_bound s n (M n)) ?_
    have u := (h.add (V_limit.const_div_atTop (1:ℝ))).const_mul 4
    simp only [add_zero,mul_zero,← add_div,← mul_div_assoc] at u
    exact u
  constructor
  · intro p
    unfold PairLimit at p
    have e := ((p.const_mul 2).sub l).sub b
    rw [show 2*(theta 3 s ^ 2/2)-theta 3 s ^ 2-0 = 0 by ring] at e
    exact e.congr' (Eventually.of_forall fun n => sub_sub_cancel _ _)
  intro a
  have e := ((b.add a).add l).div_const 2
  rw [zero_add,zero_add] at e
  refine e.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [S]
  ring

theorem pair_bias_square :
    ∀ᶠ s : ℝ in atTop, PairLimit s ↔ Tendsto (fun n => bias s n (square n)) atTop (𝓝 0) := by
  filter_upwards [eventually_gt_atTop 0,square_tail] with s hs h
  exact pair_bias_iff hs square_limit square_sublinear h

end PD3
