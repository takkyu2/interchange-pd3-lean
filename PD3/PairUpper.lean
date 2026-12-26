module

public import PD3.Concentration

/-! Upper bound for two independent uniform points, including the diagonal. -/

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


theorem size_eq_cast (n : ℕ) : ((sites 3 n).card:ℝ) = V n := congrArg Nat.cast (size_eq n)

theorem two_uniform (s : ℝ) (n : ℕ) (ω : Ω) :
    let A := sites 3 n
    let π := box s n ω
    ((uniform (Point 3 n)).pair (uniform (Point 3 n))).prob
      (fun z => z.2.val ∈ orbitIn A π z.1.val) = pairMass A π := by
  intro A π
  have q (x : Point 3 n) :
      (uniform (Point 3 n)).prob (fun y => y.val ∈ orbitIn A π x.val) =
        ((orbitIn A π x.val).card:ℝ) / A.card := by
    let B := univ.filter fun y : Point 3 n => y.val ∈ orbitIn A π x.val
    have h : B.card = (orbitIn A π x.val).card := by
      apply card_bij (fun y _ => y.val)
      · exact fun _ hy => (mem_filter.mp hy).2
      · exact fun _ _ _ _ e => Subtype.ext e
      exact fun y hy =>
        ⟨⟨y,(mem_filter.mp hy).1⟩,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
    rw [Law.prob,uniform_E,vol_eq,← size_eq_cast,← h, ← sum_ind B]
    congr 1
    apply sum_congr rfl
    intro y _
    simp [B]
  rw [Law.prob,Law.pair_E]
  change (uniform (Point 3 n)).E (fun x => (uniform (Point 3 n)).prob
    (fun y => y.val ∈ orbitIn A π x.val)) = _
  simp_rw [q]
  rw [uniform_E,vol_eq,← size_eq_cast,← sum_div,pairMass]
  rw [← Finset.sum_coe_sort A (fun x => ((orbitIn A π x).card:ℝ))]
  rw [show (sites 3 n).card = A.card from rfl]
  ring

theorem stronger_cutoff (s : ℝ) (n t : ℕ) (ω : Ω) :
    pairMass (sites 3 n) (box s n ω) ≤
      (t:ℝ) / V n + longFraction n (box s n ω) t ^ 2 := by
  let A := sites 3 n
  let π := box s n ω
  let B := A.filter fun x => Long π x t
  have h (x) (hx : x ∈ A) :
      ((orbitIn A π x).card:ℝ) ≤ (t:ℝ) + if Long π x t then (B.card:ℝ) else 0 := by
    split
    · rename_i hl
      have sub : orbitIn A π x ⊆ B := by
        intro y hy
        rw [← orbit_fiber (box_inj s n ω) (box_mem s n ω) x] at hy
        obtain ⟨e,k⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨e, (long_iff (box_inj ..) (box_mem s n ω) e t).mpr
          (by rw [k]; exact (long_iff (box_inj ..) (box_mem s n ω) hx t).mp hl)⟩
      exact le_add_of_nonneg_of_le (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card sub))
    · rename_i hl
      rw [add_zero]
      exact Nat.cast_le.mpr (short_card A π x t hl)
  have a := sum_le_sum h
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at a
  have hA : (A.card:ℝ) = V n := congrArg Nat.cast (size_eq n)
  rw [hA] at a
  change (∑ x ∈ A, ((orbitIn A π x).card:ℝ)) / (A.card:ℝ)^2 ≤
    (t:ℝ) / V n + ((B.card:ℝ) / A.card)^2
  rw [hA]
  have pos := V_pos n
  refine (div_le_div_of_nonneg_right a (sq_nonneg _)).trans_eq ?_
  change (V n * t + (B.card:ℝ) * B.card) / V n ^ 2 = _
  field_simp
theorem finite_pair_upper {s : ℝ} (hs : 0 < s) (n t : ℕ) :
    pairProb 3 s n ≤ (t:ℝ) / V n + (torusTail 3 s t n ^ 2 + 12*s*t^2 / V n) := by
  have h := (long_square s n t).1
  have b := integral_mono (pair_integrable 3 n s)
    ((integrable_const _).add h) (stronger_cutoff s n t)
  simp only [Pi.add_apply] at b
  rw [integral_add (integrable_const _) h,integral_const] at b
  simpa [pairProb] using b.trans (add_le_add le_rfl (long_variance hs n t))

theorem pair_upper {s : ℝ} (hs : 0 < s) :
    limsup (pairProb 3 s) atTop ≤ theta 3 s ^ 2 := by
  apply ge_of_tendsto ((cutoff_limit (dim := 3) s).pow 2)
  refine Eventually.of_forall fun t => ?_
  have l := (V_limit.const_div_atTop (t:ℝ)).add
    (((volume_limit (dim := 3) (by decide) s hs t).pow 2).add
      (V_limit.const_div_atTop (12*s*(t:ℝ)^2)))
  rw [zero_add,add_zero] at l
  refine le_trans ?_ l.limsup_eq.le
  exact limsup_le_limsup (Eventually.of_forall fun n => finite_pair_upper hs n t)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (pair_nonneg 3 s))).isCoboundedUnder_le
    l.isBoundedUnder_le

end PD3
