module

public import PD3.RankFourier

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks Gap Gap.Wind Pulse VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {s u η : ℝ} {n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}

def discrepancy (ζ : Fin k → R3) (x : (Fin k → ℝ) → ℝ) : Test I :=
  fun S ρ _ b => trial S x (project ζ b) ρ - forecast S x (matrix S (project ζ b)) ρ

theorem discrepancy_small (ζ : Fin k → R3) (x : (Fin k → ℝ) → ℝ) :
    VectorOrder.Small (discrepancy (I := I) ζ x) 2 := by
  intro S ρ _ b
  exact (abs_sub ..).trans ((add_le_add (Real.abs_cos_le_one _) (forecast_le ..)).trans_eq
    (by norm_num))

theorem clip_difference (ζ : Fin k → R3) (x : (Fin k → ℝ) → ℝ)
    (S : Finset I) (ρ : Equiv.Perm I) (v : I → ℝ) (b : I → R3) :
    |discrepancy ζ x S ρ v b - residual ζ x S ρ v b| ≤
      (2 * radius ζ ^ 2) * risk S b := by
  rcases le_or_gt (radius ζ ^ 2 * risk S b) ((1:ℝ)^2) with a|a
  · rw [discrepancy,residual,clamped_eq zero_le_one le_rfl a,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (risk_nn ..)
  unfold discrepancy residual
  rw [sub_sub_sub_cancel_left]
  exact (abs_sub ..).trans ((add_le_add (forecast_le ..) (forecast_le ..)).trans (by linarith))

theorem clip_price (hs : 0 < s) (ζ : Fin k → R3) (x : (Fin k → ℝ) → ℝ) (n r : ℕ) :
    |avg s n r (discrepancy (I := I) ζ x) - avg s n r (residual (I := I) ζ x)| ≤
      (2*radius ζ^2) * (avg s n r (vecPeak I) + avg s n r (vecTotal I)) := by
  obtain ⟨_,a,b⟩ := axis_int I hs n r
  have p := xRead_int (I := I) (discrepancy_small ζ x) s n r
  have q := xRead_int (I := I) (residual_small ζ x) s n r
  unfold avg
  rw [← integral_sub p q,← integral_add a b,← integral_const_mul]
  refine (abs_integral_le_integral_abs ..).trans
    (integral_mono (p.sub q).abs ((a.add b).const_mul _) ?_)
  intro ω
  have z := abs_mean (batch I (Point 3 n)) fun l =>
    clip_difference ζ x (liveSet s n ω r l) (Marks.order (physical s n ω) l)
      (xLength s n ω l) (xVector s n ω l)
  simp only [risk,Law.sub,Law.const_mul,Law.add] at z
  exact z

def EmpiricalLaw (s : ℝ) (R : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (ζ : Fin k → R3) (x : (Fin k → ℝ) → ℝ),
    BatchSmall (fun q n => avg s n (R n) (discrepancy (I := Fin (logRank q n)) ζ x))

theorem empirical_law :
    ∀ᶠ s : ℝ in atTop, ∃ R k, admissible k R ∧ VectorReorders s R ∧ SnapMix s R ∧
      EmpiricalLaw s R ∧ ∀ K, Diagonal s K R ↔ BernConcentration s K := by
  filter_upwards [rank_fourier,high_small,Marks.total_small,eventually_gt_atTop 0] with s y a b hs
  obtain ⟨R,k,z,r,m,t,w⟩ := y
  refine ⟨R,k,z,r,m,?_,w⟩
  intro i ζ x
  have g := (((a R).add (b k R z m)).mul (slow_const 3)).mul (slow_const (2 * radius ζ^2))
  have f : BatchSmall (fun q n =>
      avg s n (R n) (discrepancy (I := Fin (logRank q n)) ζ x) -
      avg s n (R n) (residual (I := Fin (logRank q n)) ζ x)) := by
    refine g.mono (Eventually.of_forall fun q => Eventually.of_forall fun n => ?_)
    have p := clip_price (I := Fin (logRank q n)) hs ζ x n (R n)
    rwa [peak_eq hs,total_eq hs,← mul_add] at p
  exact (f.add (t i ζ x)).congr fun q n => sub_add_cancel _ _

end Blocks

end PD3
