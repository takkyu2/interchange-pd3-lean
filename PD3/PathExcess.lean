module

public import PD3.PathWave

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

open Separation
variable {η : ℝ} {m j : ℕ} {R : ℕ → ℕ} {ω : Ω} {y : I → Point 3 n}

open Gap Gap.Wind Pulse
variable {A B L : ℝ}

def excess (g B K : ℝ) (ζ : Fin l → R3) : Test I :=
  fun S ρ x b => 2 * ind ((S.card:ℝ) < g+1) +
    (2*g^2*Blocks.radius ζ^2) * risk S b + (B+2) * gaugeSum K ζ S ρ x b

omit [DecidableEq I] in
theorem excess_low (B : ℝ) (g K : ℝ) (ζ : Fin l → R3)
    (S : Finset I) (ρ : Equiv.Perm I) (x : I → ℝ) (b : I → R3) :
    B * gaugeSum K ζ S ρ x b ≤ excess g B K ζ S ρ x b := by
  unfold excess
  have i := (ind_mem ((S.card:ℝ) < g+1)).1
  have r := risk_nn S b
  exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by norm_num)) (gauge_sum_nn ..))

omit [DecidableEq I] in
theorem excess_nn (p : 0 ≤ B) (g K : ℝ) (ζ : Fin l → R3)
    (S : Finset I) (ρ : Equiv.Perm I) (x : I → ℝ) (b : I → R3) :
    0 ≤ excess g B K ζ S ρ x b :=
  (mul_nonneg p (gauge_sum_nn ..)).trans (excess_low B ..)

omit [DecidableEq I] in
theorem excess_bad (p : 0 ≤ B) (q : 0 < g) (h : ¬Eligible g K ζ S ρ x b) :
    2 ≤ excess g B K ζ S ρ x b := by
  have i := (ind_mem ((S.card:ℝ) < g+1)).1
  have r := risk_nn S b
  have z := gauge_sum_nn K ζ S ρ x b
  unfold excess
  by_cases c : (S.card:ℝ) < g+1
  · rw [ind_true c,mul_one]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  by_cases j : Blocks.radius ζ ^ 2 * risk S b ≤ (1/g)^2
  · have a : 1 ≤ gaugeSum K ζ S ρ x b := not_lt.mp fun v => h ⟨not_lt.mp c,j,v⟩
    exact le_add_of_nonneg_of_le (by positivity) ((le_add_of_nonneg_left p).trans
      (le_mul_of_one_le_right (by positivity) a))
  have t := not_le.mp j
  rw [div_pow,one_pow,div_lt_iff₀ (by positivity)] at t
  exact le_trans (le_add_of_nonneg_of_le (by positivity) (by linarith only [t]))
    (le_add_of_nonneg_right (by positivity))

theorem excess_mean (hs : 0 < s) (n m : ℕ) (g B K : ℝ) (ζ : Fin l → R3) :
    Integrable (xRead s n m (excess (I := I) g B K ζ)) (law 3 s) ∧
    avg s n m (excess (I := I) g B K ζ) =
      2 * (∫ ω, few I s n m g ω ∂law 3 s) +
      (2*g^2*Blocks.radius ζ^2) * (avg s n m (vecPeak I) + avg s n m (vecTotal I)) +
      (B+2)*avg s n m (gaugeSum (I := I) K ζ) := by
  obtain ⟨_,a,b⟩ := axis_int I hs n m
  have p := (few_int I s n m g).const_mul 2
  have q := (a.add b).const_mul (2*g^2*Blocks.radius ζ^2)
  have z := (gauge_read (I := I) s K n m ζ).1.const_mul (B+2)
  have w : xRead s n m (excess (I := I) g B K ζ) = fun ω =>
      2 * few I s n m g ω +
      (2*g^2*Blocks.radius ζ^2) * (xRead s n m (vecPeak I) ω + xRead s n m (vecTotal I) ω) +
      (B+2) * xRead s n m (gaugeSum (I := I) K ζ) ω := by
    funext ω
    simp only [excess,risk,xRead,Law.add,Law.const_mul]
    rfl
  unfold avg
  rw [w]
  refine ⟨(p.add q).add z,?_⟩
  refine (integral_add (p.add q) z).trans ?_
  refine (congrArg (· + _) (integral_add p q)).trans ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add a b]

end ArcRoot

end PD3
