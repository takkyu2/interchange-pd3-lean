module

public import PD3.OrbitRank

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3


namespace Blocks
open Marks Equiv Equiv.Perm
variable {I : Type} [DecidableEq I] [Fintype I]
  {S B C : Finset I} {σ ρ : Perm I} {i j : I} {ε : ℝ}
open Stein Real
variable {k : ℕ} {M δ : ℝ}
  {w : Fin k → I → ℝ} {G : Fin k → Fin k → ℝ}

def rankTotal (S : Finset I) (ρ : Perm I) (w : Fin k → I → ℝ) :=
  ∑ a, ∑ i ∈ byRank S ρ k a, w a i

def trial (S : Finset I) (x : (Fin k → ℝ) → ℝ) (w : Fin k → I → ℝ) (ρ : Perm I) :=
  cos (rankTotal S ρ w + x (fractions S ρ k))

def forecast (S : Finset I) (x : (Fin k → ℝ) → ℝ) (G : Fin k → Fin k → ℝ) (ρ : Perm I) :=
  damp (bridgeQuad (props S ρ k) G) * cos (x (fractions S ρ k))

theorem forecast_le (S : Finset I) (x : (Fin k → ℝ) → ℝ) (G : Fin k → Fin k → ℝ)
    (ρ : Perm I) : |forecast S x G ρ| ≤ 1 := by
  rw [forecast,abs_mul,abs_of_nonneg (damp_range _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (damp_range _).2).trans (abs_cos_le_one _)

theorem total_image (h : σ.support ≤ S) (ρ : Perm I) (w : Fin k → I → ℝ) :
    rankTotal S (relabel σ ρ) w = assigned (byRank S ρ k) w σ := by
  refine sum_congr rfl fun a _ => ?_
  rw [byRank,group_image h,sum_image σ.injective.injOn]; rfl

theorem trial_mix (S : Finset I) (x : (Fin k → ℝ) → ℝ)
    (w : Fin k → I → ℝ) (ρ : Perm I) :
    (shuffle S).E (fun σ => trial S x w (relabel σ ρ)) =
    (shuffle S).E (fun σ => cos (assigned (byRank S ρ k) w σ + x (fractions S ρ k))) := by
  apply shuffle_congr
  intro σ h
  rw [trial,total_image h,fractions_image h]

/-- The estimate is uniform in all count-based phases x. -/
theorem rank_approx (p : 2 ≤ (S.card:ℝ)) (wd : 1/((S.card:ℝ)-1) ≤ δ) (d : δ ≤ 1)
    (b : ∀ i j, |G i j| ≤ M) (b₀ : 0 ≤ M)
    (e : ∀ i j, |(∑ l ∈ S, w i l * w j l) - G i j| ≤ δ)
    (t : ∀ i, |∑ l ∈ S, w i l| ≤ δ)
    (m : ∀ i l, l ∈ S → |w i l| ≤ δ) (x : (Fin k → ℝ) → ℝ) :
    |(shuffle S).E (trial S x w) - (shuffle S).E (forecast S x G)| ≤ fee (Fin k) M * δ := by
  apply relabel_compare
  intro ρ _
  rw [trial_mix,forecast,← rank_form]
  exact block_characteristic (h := byRank S ρ k) (G := G) (w := w) p wd d
    (fun i => subset S ρ i.val) b b₀ e t m (x (fractions S ρ k))

end Blocks

end PD3
