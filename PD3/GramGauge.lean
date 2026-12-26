module

public import PD3.LevyRank

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks Gap Gap.Wind Pulse VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {s u η : ℝ} {n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}
open Separation
variable {A : ℝ}
open Real
variable {β : ℝ} {α : Fin k → ℝ}

open Stein
variable {a B K : ℝ}

variable {v w : R3} {S : Finset I} {b : I → R3} {G : Fin k → Fin k → ℝ}

def productAt (v w : R3) (S : Finset I) (b : I → R3) :=
  ∑ l ∈ S, scalar v (b l) * scalar w (b l)

def gauge (K : ℝ) (v w : R3) : Test I :=
  fun S _ _ b => min 1 |productAt v w S b - K * scalar v w|

omit [Fintype I] [DecidableEq I] in
theorem gauge_range (K : ℝ) (v w : R3) (S : Finset I) (ρ : Equiv.Perm I)
    (x : I → ℝ) (b : I → R3) :
    gauge K v w S ρ x b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (abs_nonneg _),min_le_left ..⟩

omit [Fintype I] [DecidableEq I] in
theorem gauge_small (K : ℝ) (v w : R3) :
    VectorOrder.Small (gauge (I := I) K v w) 1 := by
  intro S ρ x b
  have y := gauge_range K v w S ρ x b
  rw [abs_of_nonneg y.1]; exact y.2

def gaugeSum (K : ℝ) (ζ : Fin k → R3) : Test I :=
  fun S ρ x b => ∑ i, ∑ j, gauge K (ζ i) (ζ j) S ρ x b

def amp (k : ℕ) := 2 + vol (Fin k) * (vol (Fin k) * 2)

theorem amp_nn (k : ℕ) : 0 ≤ amp k := by unfold amp vol; positivity

omit [Fintype I] [DecidableEq I] in
theorem gauge_sum_nn (K : ℝ) (ζ : Fin k → R3) (S : Finset I) (ρ : Equiv.Perm I)
    (x : I → ℝ) (b : I → R3) : 0 ≤ gaugeSum K ζ S ρ x b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => (gauge_range ..).1

omit [Fintype I] [DecidableEq I] in
theorem gauge_matrix {p : Fin k → ℝ} (h : ∀ i, 0 ≤ p i) (μ K : ℝ)
    (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ)
    (S : Finset I) (ρ : Equiv.Perm I) (x : I → ℝ) (b : I → R3) :
    |signal μ (matrix S (project ζ b)) α β p - signal μ (isotropic K ζ) α β p| ≤
      amp k * gaugeSum K ζ S ρ x b := by
  have r := gauge_sum_nn K ζ S ρ x b
  have z : 0 ≤ vol (Fin k) := Nat.cast_nonneg _
  rcases le_or_gt 1 (gaugeSum K ζ S ρ x b) with l|l
  · refine (abs_sub ..).trans ((add_le_add (signal_abs ..) (signal_abs ..)).trans ?_)
    exact (le_trans (by norm_num : (1:ℝ)+1 ≤ 2)
      (le_add_of_nonneg_right (mul_nonneg z (mul_nonneg z (by norm_num))))).trans
        (le_mul_of_one_le_right (amp_nn k) l)
  have f (i j : Fin k) :
      |matrix S (project ζ b) i j - isotropic K ζ i j| ≤ gaugeSum K ζ S ρ x b := by
    have a : gauge K (ζ i) (ζ j) S ρ x b ≤ gaugeSum K ζ S ρ x b :=
      (single_le_sum (f := fun j => gauge K (ζ i) (ζ j) S ρ x b)
        (fun _ _ => (gauge_range ..).1) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, gauge K (ζ i) (ζ j) S ρ x b)
        (fun _ _ => sum_nonneg fun _ _ => (gauge_range ..).1) (mem_univ i))
    exact (min_le_iff.mp a).resolve_left (not_le.mpr l)
  refine (signal_matrix μ h r f α β).trans ?_
  unfold amp
  rw [add_mul,mul_assoc,mul_assoc]
  exact le_add_of_nonneg_left (by positivity)


theorem gauge_read (s K : ℝ) (n r : ℕ) (ζ : Fin k → R3) :
    Integrable (xRead s n r (gaugeSum (I := I) K ζ)) (law 3 s) ∧
    avg s n r (gaugeSum (I := I) K ζ) =
      ∑ i, ∑ j, avg s n r (gauge (I := I) K (ζ i) (ζ j)) := by
  have a (i j : Fin k) (_ : j ∈ univ) :=
    xRead_int (gauge_small (I := I) K (ζ i) (ζ j)) s n r
  have d (i : Fin k) (_ : i ∈ univ) := integrable_finsetSum _ (a i)
  have e : xRead s n r (gaugeSum (I := I) K ζ) = fun ω =>
      ∑ i, ∑ j, xRead s n r (gauge (I := I) K (ζ i) (ζ j)) ω := by
    funext ω
    unfold xRead gaugeSum
    refine (Law.sum (batch I (Point 3 n)) univ
      (fun i l => ∑ j, view s n r (gauge K (ζ i) (ζ j)) ω l)).trans ?_
    exact sum_congr rfl fun i _ => Law.sum _ _ (fun j l => view s n r (gauge K (ζ i) (ζ j)) ω l)
  unfold avg
  rw [e]
  refine ⟨integrable_finsetSum _ d,?_⟩
  rw [integral_finsetSum _ d]
  exact sum_congr rfl fun i _ => integral_finsetSum _ (a i)

/-- Convergence in probability of one bilinear projection of the incoming arc matrix. -/
def Calibrated (s K : ℝ) (R : ℕ → ℕ) (v w : R3) :=
  ∀ᶠ q : ℕ in atTop, Tendsto (fun n =>
    avg s n (R n) (gauge (I := Fin (logRank q n)) K v w)) atTop (𝓝 0)

def GramLimit (s K : ℝ) (R : ℕ → ℕ) := ∀ v w, Calibrated s K R v w

theorem gauge_limit (a : ∀ i j, Calibrated s K R (ζ i) (ζ j)) :
    ∀ᶠ q : ℕ in atTop, Tendsto (fun n =>
      avg s n (R n) (gaugeSum (I := Fin (logRank q n)) K ζ)) atTop (𝓝 0) := by
  have b := eventually_all.mpr fun i => eventually_all.mpr fun j => a i j
  filter_upwards [b] with q h
  simp_rw [fun n => (gauge_read (I := Fin (logRank q n)) s K n (R n) ζ).2]
  simpa only [sum_const_zero] using
    tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ fun j _ => h i j)


end Blocks

end PD3
