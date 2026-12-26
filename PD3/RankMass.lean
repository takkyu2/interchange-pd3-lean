module

public import PD3.Rank
public import PD3.PairUpper

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

theorem share_le_one (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) : share s n ω i ≤ 1 :=
  (share_bound ..).trans (div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (by positivity))

theorem share_integrable (s : ℝ) (n i k : ℕ) :
    Integrable (fun ω => share s n ω i ^ k) (law 3 s) := by
  refine (integrable_const (1:ℝ)).mono' ((share_meas s n i).pow_const k).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (share_nonneg ..) _)]
  exact pow_le_one₀ (share_nonneg ..) (share_le_one ..)

theorem ranked_pair (s : ℝ) (n : ℕ) (ω : Ω) :
    ∑ i ∈ range (loops s n ω).card, share s n ω i ^ 2 =
      pairMass (sites 3 n) (box s n ω) := by
  let A := sites 3 n
  let π := box s n ω
  have a := regroup (box_inj s n ω) (box_mem s n ω)
    (fun x => ((orbitIn A π x).card:ℝ))
  have p (C) (hc : C ∈ loops s n ω) :
      ∑ x ∈ C, ((orbitIn A π x).card:ℝ) = (C.card:ℝ)^2 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    change ∑ x ∈ orbitIn A π z, ((orbitIn A π x).card:ℝ) = ((orbitIn A π z).card:ℝ)^2
    have q (x) (hx : x ∈ orbitIn A π z) : orbitIn A π x = orbitIn A π z := by
      rw [← orbit_fiber (box_inj ..) (box_mem s n ω) z] at hx
      exact (mem_filter.mp hx).2
    rw [sum_congr rfl (fun x hx => congrArg (fun C : Finset Loc => (C.card:ℝ)) (q x hx)),
      sum_const,nsmul_eq_mul,_root_.sq]
  simp only [share,lengthAt,cycleAt,div_pow]
  rw [←sum_div,rank_sum _ (fun C => (C.card:ℝ)^2),←sum_congr rfl p,loops,a,
    pairMass,size_eq_cast]

theorem ranked_tail (s : ℝ) (n : ℕ) (ω : Ω) (K : ℕ) :
    pairMass (sites 3 n) (box s n ω) - ∑ i ∈ range K, share s n ω i ^ 2 ∈
      Set.Icc 0 (1/((K:ℝ)+1)) := by
  rw [← ranked_pair]
  rcases le_total K (loops s n ω).card with h|h
  · rw [← sum_sdiff_eq_sub (range_mono h)]
    refine ⟨sum_nonneg fun _ _ => sq_nonneg _,?_⟩
    let T := range (loops s n ω).card \ range K
    have e : ∑ i ∈ T, share s n ω i ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ =>
        share_nonneg s n ω i)).trans_eq (share_sum ..)
    refine le_trans ?_ (mul_le_of_le_one_left (by positivity) e)
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have u := Nat.le_of_not_lt (mt mem_range.mpr (mem_sdiff.mp hi).2)
    rw [_root_.sq]
    exact mul_le_mul_of_nonneg_left ((share_anti s n ω u).trans (share_bound ..)) (share_nonneg ..)
  have e := sum_subset (f := fun i => share s n ω i ^ 2) (range_mono h)
    (fun i _ hi => by rw [share_pad (not_lt.mp (mt mem_range.mpr hi))]; norm_num)
  rw [e,sub_self]
  exact ⟨le_rfl,by positivity⟩

theorem pair_rank_expectation (s : ℝ) (n K : ℕ) :
    pairProb 3 s n - ∑ i ∈ range K, ∫ ω, share s n ω i ^ 2 ∂law 3 s ∈
      Set.Icc 0 (1/((K:ℝ)+1)) := by
  have h (i) (_ : i ∈ range K) := share_integrable s n i 2
  rw [pairProb,←integral_finsetSum _ h,←integral_sub (pair_integrable ..)
    (integrable_finsetSum _ h)]
  refine ⟨integral_nonneg (fun ω => (ranked_tail s n ω K).1),?_⟩
  refine (integral_mono ((pair_integrable 3 n s).sub (integrable_finsetSum _ h))
    (integrable_const _) (fun ω => (ranked_tail s n ω K).2)).trans_eq ?_
  simp

theorem mass_rank_bound (s : ℝ) (n : ℕ) (ω : Ω) (K t : ℕ) :
    ∑ i ∈ range K, share s n ω i ≤
      (longCount s n t ω:ℝ)/V n + K*((t:ℝ)/V n) := by
  let g := fun C : Finset Loc => if t < C.card then (C.card:ℝ)/V n else 0
  have p (C) : 0 ≤ g C := by unfold g; split; exact div_nonneg (Nat.cast_nonneg _) (V_pos n).le; rfl
  have u : ∑ i ∈ range K, g (cycleAt s n ω i) ≤ (longCount s n t ω:ℝ)/V n := by
    have a : ∑ i ∈ range (loops s n ω).card, g (cycleAt s n ω i) =
        (longCount s n t ω:ℝ)/V n := by
      unfold cycleAt longCount
      rw [rank_sum _ g]
      unfold g
      rw [← sum_filter,← sum_div,Nat.cast_sum]
    rw [← a]
    rcases le_total K (loops s n ω).card with h|h
    · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => p _)
    exact le_of_eq (sum_subset (f := fun i => g (cycleAt s n ω i)) (range_mono h)
      (fun i _ hi => by simp [cycleAt,entry_zero (not_lt.mp (mt mem_range.mpr hi)),g])).symm
  have v : 0 ≤ (t:ℝ) / V n := div_nonneg (Nat.cast_nonneg _) (V_pos n).le
  refine le_trans ?_ (add_le_add_left u _)
  rw [← nsmul_eq_mul,← card_range K,← sum_const,card_range,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold g
  split
  · exact le_add_of_nonneg_right v
  rename_i h
  rw [zero_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_not_gt h)) (V_pos n).le

theorem Nm_rank_lower (s : ℝ) (n K : ℕ) :
    (∑ i ∈ range K, ∫ ω, share s n ω i ∂law 3 s) -
      K * ((square n:ℝ)/V n) ≤ Nm s n/V n := by
  have h (i) (_ : i ∈ range K) : Integrable (fun ω => share s n ω i) (law 3 s) := by
    simpa only [pow_one] using share_integrable s n i 1
  have a := integral_mono (integrable_finsetSum _ h)
    (((longCount_integrable s n (square n)).div_const (V n)).add (integrable_const _))
    (fun ω => mass_rank_bound s n ω K (square n))
  simp only [Pi.add_apply] at a
  rw [integral_finsetSum _ h,integral_add ((longCount_integrable ..).div_const _)
    (integrable_const _),integral_div,integral_const,probReal_univ,one_smul] at a
  rw [Nm,add_div]
  exact (sub_le_iff_le_add.mpr a).trans (le_add_of_nonneg_left
    (div_nonneg (Nat.cast_nonneg _) (V_pos n).le))

/-- Only finite lists and their first moments enter this implication. -/
theorem Nm_of_prefix {s : ℝ} (hs : 0 < s)
    (p : ℕ → ℝ) (h : Tendsto p atTop (𝓝 (theta 3 s)))
    (hK : ∀ K : ℕ, Tendsto (fun n => ∑ i ∈ range K, ∫ ω, share s n ω i ∂law 3 s)
        atTop (𝓝 (p K))) :
    Tendsto (fun n => Nm s n / V n) atTop (𝓝 (theta 3 s)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨K,hb'⟩ := (h.eventually (lt_mem_nhds hb)).exists
    have a := (hK K).sub (square_sublinear.const_mul (K:ℝ))
    rw [mul_zero,sub_zero] at a
    filter_upwards [a.eventually (lt_mem_nhds hb')] with n en
    exact lt_of_lt_of_le en (Nm_rank_lower s n K)
  intro b hb
  obtain ⟨k,hk⟩ := ((cutoff_limit (dim := 3) s).eventually (gt_mem_nhds hb)).exists
  have a := inv_side_limit.add (volume_limit (dim := 3) (by decide) s hs k)
  rw [zero_add] at a
  filter_upwards [a.eventually (gt_mem_nhds hk), square_limit.eventually (eventually_ge_atTop k)]
    with n en hn
  rw [Nm_eq]
  exact (add_le_add le_rfl (tail_anti s n hn)).trans_lt en

theorem pair_of_prefix {s v : ℝ} (p : ℕ → ℝ) (h : Tendsto p atTop (𝓝 v))
    (hK : ∀ K : ℕ, Tendsto (fun n => ∑ i ∈ range K, ∫ ω, share s n ω i ^ 2 ∂law 3 s)
        atTop (𝓝 (p K))) :
    Tendsto (pairProb 3 s) atTop (𝓝 v) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨K,hb'⟩ := (h.eventually (lt_mem_nhds hb)).exists
    filter_upwards [(hK K).eventually (lt_mem_nhds hb')] with n hn
    exact lt_of_lt_of_le hn (sub_nonneg.mp (pair_rank_expectation s n K).1)
  intro b hb
  have a : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_atTop_mono (fun k : ℕ => show (k:ℝ) ≤ k+1 by linarith) tendsto_natCast_atTop_atTop) _
  have e := h.add a
  rw [add_zero] at e
  obtain ⟨K,hb'⟩ := (e.eventually (gt_mem_nhds hb)).exists
  filter_upwards [((hK K).add_const (1/((K:ℝ)+1))).eventually (gt_mem_nhds hb')]
    with n hn
  exact lt_of_le_of_lt (sub_le_iff_le_add'.mp (pair_rank_expectation s n K).2) hn

end PD3
