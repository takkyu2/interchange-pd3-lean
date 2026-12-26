module

public import PD3.PrefixKernel

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks PD3.Normal
open scoped BoundedContinuousFunction
variable {s K θ : ℝ} {k n l : ℕ} {r : Fin l → Fin k} {u : Fin l → unitInterval}
  {ζ : Fin l → R3} {α : Fin k → ℝ} {β : ℝ}

open Stein Real
variable {G : Fin l → Fin l → ℝ}

open Marks VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {b : I → R3} {p : Fin k → ℝ} {M e d g : ℝ}

variable {x : I → ℝ} {F : Reader k}

def Eligible (g K : ℝ) (ζ : Fin l → R3) (S : Finset I) (ρ : Equiv.Perm I)
    (x : I → ℝ) (b : I → R3) : Prop :=
  g+1 ≤ (S.card:ℝ) ∧ Blocks.radius ζ ^ 2 * risk S b ≤ (1/g)^2 ∧
    gaugeSum K ζ S ρ x b < 1

omit [DecidableEq I] in
theorem Eligible.close (y : Eligible g K ζ S ρ x b) (i j : Fin l) :
    |matrix S (project ζ b) i j - isotropic K ζ i j| ≤ gaugeSum K ζ S ρ x b := by
  have a : gauge K (ζ i) (ζ j) S ρ x b ≤ gaugeSum K ζ S ρ x b :=
    (single_le_sum (f := fun j => gauge K (ζ i) (ζ j) S ρ x b)
      (fun _ _ => (gauge_range ..).1) (mem_univ j)).trans
    (single_le_sum (f := fun i => ∑ j, gauge K (ζ i) (ζ j) S ρ x b)
      (fun _ _ => sum_nonneg fun _ _ => (gauge_range ..).1) (mem_univ i))
  exact (min_le_iff.mp a).resolve_left (not_le.mpr y.2.2)

theorem random_eq (F : Reader k) (S : Finset I) (ρ : Equiv.Perm I) (x : I → ℝ) (b : I → R3) :
    randomRead F S ρ x b =
    over (launches S ρ k) (fun a => (shuffle S).E fun σ =>
      F (fractions S ρ k) (sketch ρ (b ∘ σ) a)) :=
  over_expect (shuffle S) (launches S ρ k) (fun a σ => F (fractions S ρ k) (sketch ρ (b ∘ σ) a))

theorem block_eq (σ : Equiv.Perm I) (a : Fin k → I) :
    oscTest r u ζ α β p (sketch ρ (b ∘ σ) a) =
    cos (assigned (segments r u ρ a) (project ζ b) σ + phase α β p) := by
  unfold oscTest assigned
  congr 2
  exact sum_congr rfl fun i _ => (sum_project ζ (b ∘ σ) i (segments r u ρ a i)).symm

theorem block_phase (y : Eligible g K ζ S ρ x b) (h : 1 ≤ g)
    (a₀ : a ∈ launches S ρ k)
    (m : 0 ≤ M) (v : ∀ i j, |isotropic K ζ i j| ≤ M) :
    |(shuffle S).E (fun σ => oscTest r u ζ α β p (sketch ρ (b ∘ σ) a)) -
      damp (blockVar S (segments r u ρ a) (isotropic K ζ)) * cos (phase α β p)| ≤
        fee (Fin l) M * (1/g + gaugeSum K ζ S ρ x b) := by
  let δ := max (1/g) (gaugeSum K ζ S ρ x b)
  have w := zero_lt_one.trans_le h
  have q := (one_div_pos.mpr w).le
  have t : 1/g ≤ δ := le_max_left ..
  have z : δ ≤ 1 :=
    max_le ((one_div_le_one_div_of_le zero_lt_one h).trans_eq (div_one _)) y.2.2.le
  have e : δ ≤ 1/g + gaugeSum K ζ S ρ x b :=
    max_le (le_add_of_nonneg_right (gauge_sum_nn ..)) (le_add_of_nonneg_left q)
  simp_rw [block_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (fee_nn _ m))
  refine block_characteristic (by linarith only [h,y.1])
    ((one_div_le_one_div_of_le w (by linarith only [y.1])).trans t) z
    (fun i => prefix_live a₀ _ _) v m (fun i j => (y.close i j).trans (le_max_right ..))
      (fun i => le_trans ?_ t) (fun i j _ => le_trans ?_ t) _
  · exact le_of_sq_le_sq (by rw [sq_abs]; exact (project_net ζ b S i).trans y.2.1) q
  exact le_of_sq_le_sq (by rw [sq_abs]; exact (project_at ζ b S i j).trans y.2.1) q

end ArcRoot

end PD3
