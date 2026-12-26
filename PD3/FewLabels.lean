module

public import PD3.VectorBound

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks Gap Gap.Wind Pulse VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {s u η : ℝ} {n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}

def few (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) (u : ℝ) (ω : Ω) :=
  (batch I (Point 3 n)).E fun x => ind (((liveSet s n ω r x).card:ℝ) < u+1)

variable (I) in
theorem few_int (s : ℝ) (n r : ℕ) (u : ℝ) : Integrable (few I s n r u) (law 3 s) :=
  MarkedCurrent.state_integrable s n fun σ =>
    (batch I (Point 3 n)).E fun x => ind (((roster σ x r).card:ℝ) < u+1)

variable (I) in
theorem few_nn (s : ℝ) (n r : ℕ) (u : ℝ) (ω : Ω) : 0 ≤ few I s n r u ω :=
  Law.nonneg_E _ fun _ => (ind_mem _).1

theorem few_le [Nonempty I] (a : 0 < η) (g : η ≤ 1)
    (b : 2*η ≤ Nm s n / V n) (d : u+1 ≤ η * Fintype.card I) (r : ℕ) (ω : Ω) :
    few I s n r u ω ≤ (1/η) * Marks.budget I s n r ω := by
  obtain ⟨z,hz⟩ := sites_nonempty n
  have m : orbitIn (sites 3 n) (box s n ω) z ∈ loops s n ω := mem_image_of_mem _ hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (slip_mean (r := r) m)
    (one_div_pos.mpr a).le)
  rw [← Law.const_mul]
  apply Law.mono
  intro x
  by_cases h : ((liveSet s n ω r x).card:ℝ) < u+1
  · rw [ind_true h,one_div,← div_eq_inv_mul,le_div_iff₀ a,one_mul]
    by_cases e : defect (physical s n ω) x r
    · exact (g.trans_eq (ind_true e).symm).trans slip_floor
    have v := slip_report (C := orbitIn (sites 3 n) (box s n ω) z) e
    have p : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    have q := (div_le_iff₀ p).mpr (h.le.trans d)
    exact le_trans (by linarith only [q,b]) ((neg_le_abs _).trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans v))
  rw [ind_false h]
  exact mul_nonneg (one_div_pos.mpr a).le slip_nn

variable (I) in
theorem budget_formula (s : ℝ) (n r : ℕ) :
    Integrable (Marks.budget I s n r) (law 3 s) ∧
    (∫ ω, Marks.budget I s n r ω ∂law 3 s) =
      2*noise (Fintype.card I) + ∫ ω, sampleLoss I s n r ω ∂law 3 s := by
  have j : Integrable (sampleLoss I s n r) (law 3 s) := by
    simpa only [pow_one] using Marks.loss_int I s n r 1
  have e : Marks.budget I s n r = fun ω => 2*noise (Fintype.card I)+sampleLoss I s n r ω := by
    funext ω
    rw [Marks.budget,sampleLoss,add_assoc]
  rw [e]
  refine ⟨(integrable_const _).add j,?_⟩
  rw [integral_add (integrable_const _) j,integral_const]
  simp


theorem budget_wide :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R →
      BatchSmall (fun q n => ∫ ω, Marks.budget (Fin (logRank q n)) s n (R n) ω ∂law 3 s) := by
  filter_upwards [sampleLoss_power] with s b
  intro k R a
  have x : BatchSmall (fun q n =>
      ∫ ω, sampleLoss (Fin (logRank q n)) s n (R n) ω ∂law 3 s) := by
    refine BatchSmall.embed (fun q => LogNegligible.power
      ((b k R a _ (logRank_slow q)).sqrt.mono ?_))
    filter_upwards with n
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    let I := Fin (logRank q n)
    have j : Integrable (sampleLoss I s n (R n)) (law 3 s) := by
      simpa only [pow_one] using Marks.loss_int I s n (R n) 1
    have z := TailEstimate.integrated (integrable_const (1:ℝ)) (Marks.loss_int I s n (R n) 2) j
      (fun _ => zero_le_one) (fun _ => sq_nonneg _) (fun ω => (one_mul _).symm.le)
    simpa only [integral_const,probReal_univ,one_smul,one_mul] using z
  have y : BatchSmall (fun q n => noise (logRank q n)) := fun _ h => noise_wide h
  refine ((y.mul (slow_const 2)).add x).congr fun q n => ?_
  rw [(budget_formula ..).2,Fintype.card_fin]


end Blocks

end PD3
