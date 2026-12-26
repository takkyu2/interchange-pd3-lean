module

public import PD3.AbelSample
public import PD3.VarianceGrowth
public import PD3.Reduction

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

variable {s K : ℝ}

theorem theta_of_second (hK : 0 < K)
    (t : Tendsto (fun k => rawSecond s k / k) atTop (𝓝 K)) :
    0 < theta 3 s := by
  by_contra! h
  have z : (law 3 s).real (infiniteOrigin s) = 0 :=
    le_antisymm h measureReal_nonneg
  have e := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp z
  have b (k) : rawSecond s k / k = 0 := by
    rw [rawSecond,Measure.restrict_eq_zero.mpr e,integral_zero_measure,zero_div]
  simp only [b] at t
  exact hK.ne (tendsto_nhds_unique tendsto_const_nhds t)

theorem physical_iff_abel (hs : 0 < s) :
    Physical s K ↔ 0 < K ∧ Tendsto (abel (rawSecond s)) (𝓝[<] 1) (𝓝 K) := by
  rw [coefficient_reduction hs]
  constructor
  · exact fun h => ⟨h.2.1,Abel.converse h.2.2⟩
  rintro ⟨hK,t⟩
  have a := Abel.recover (raw_variation hs) (raw_zero s) (raw_nonneg s) t
  exact ⟨theta_of_second hK a,hK,a⟩

theorem physical_iff_geometric (hs : 0 < s) :
    Physical s K ↔ 0 < K ∧ Tendsto (Abel.geometric (rawSecond s)) atTop (𝓝 K) := by
  rw [coefficient_reduction hs,
    Abel.geometric_iff (raw_variation hs) (raw_zero s) (raw_nonneg s)]
  exact ⟨And.right,fun h => ⟨theta_of_second h.1 h.2,h⟩⟩

theorem strong_iff_geometric :
    StrongTheorem ↔ ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, 0 < K ∧ Tendsto (Abel.geometric (rawSecond s)) atTop (𝓝 K) ∧
        Joint s K ∧ MomentUpper s (13*K^2/24) 2 := by
  rw [strong_iff]
  refine exists_congr fun s₀ => and_congr_right fun hs₀ =>
    forall_congr' fun s => forall_congr' fun hs => exists_congr fun K => ?_
  rw [physical_iff_geometric (hs₀.trans_le hs),and_assoc]

end PD3
