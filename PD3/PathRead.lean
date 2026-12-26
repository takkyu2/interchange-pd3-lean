module

public import PD3.PathMarch

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks Marks Gap Gap.Wind VectorOrder
variable {s η K : ℝ} {n r k m j : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {y : I → Point 3 n}

open Equiv
variable {i : I} {u v : unitInterval} {b : I → R3}

open TraceArc PD3.Dyadic
variable {G M H : ℕ}

variable {L Q ε : ℝ} {R : ℕ → ℕ}


abbrev Track (k : ℕ) := Fin k → unitInterval → R3

abbrev Reader (k : ℕ) := (Fin k → ℝ) → Track k → ℝ

def Light (F : Reader k) := ∀ x f, |F x f| ≤ 1

def Stable (F : Reader k) (L : ℝ) :=
  ∀ x y f g (e : ℝ), 0 ≤ e → (∀ i, |x i - y i| ≤ e) →
    (∀ i u d, |f i u d - g i u d| ≤ e) → |F x f - F y g| ≤ L*e

variable {F : Reader k}

def read (F : Reader k) (o : Observation k) :=
  F (fun i => (o i).1) (fun i u => (o i).2 u)

def sketch (ρ : Perm I) (b : I → R3) (a : Fin k → I) : Track k :=
  fun i => march ρ b (a i)

def display (F : Reader k) : Test I :=
  fun S ρ _ b => over (launches S ρ k) fun a => F (fractions S ρ k) (sketch ρ b a)

theorem display_small (h : Light F) : Small (display (I := I) F) 1 :=
  fun _ _ _ _ => over_abs zero_le_one (fun _ _ => h _ _)

theorem display_smooth (p : 0 ≤ L) (h : Stable F L) :
    Smooth (display (I := I) F) (L * vol I) := by
  intro S ρ a b c d u e w
  have v : 0 ≤ vol I := Nat.cast_nonneg _
  rw [display,display,← over_sub,mul_assoc]
  refine over_abs (by positivity) (fun t _ => h _ _ _ _ _ (by positivity) ?_ ?_)
  · intro i; rw [sub_self,abs_zero]; positivity
  intro i f j
  rw [sketch,sketch,march,march,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g := fun _ => u) fun l _ =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (w l j)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) e

theorem display_true (a : resolved s n r k η ω y) (h : volumeN n ≤ G*M)
    (p : 0 < M) (hH : 0 < H)
    (e : timing I n M (clocks s n k M G ω y) ≤ H/V n)
    (c : 0 ≤ L) (g : Stable F L) :
    |filled s n k (read F) ω y - view s n r (display F) ω y| ≤
      L * samplingError s n r ω y + L * swing s n H ω := by
  have q := (stable_roster a.clear).1.1
  have u := swing_nn s n H ω
  have z : 0 ≤ samplingError s n r ω y := sampling_nn
  rw [filled_eq a,rooted,view,display,launches_eq a,← over_sub,← mul_add]
  refine over_abs (by positivity) ?_
  intro f hf
  refine g _ _ _ _ _ (add_nonneg z u) (fun i => ?_) (fun i v d => ?_)
  · rw [abs_sub_comm]
    exact (a.fractions_close i).trans (le_add_of_nonneg_right u)
  exact (march_close h p hH e q (in_choices.mp hf i) i.isLt v d).trans
    (le_add_of_nonneg_left z)

theorem read_bound (g : Light F) (o : Observation k) : |read F o| ≤ 1 := g _ _

theorem read_int (g : Light F) (s : ℝ) (n : ℕ) :
    Integrable (conditional s n k (read F)) (law 3 s) := by
  refine (integrable_const (1:ℝ)).mono' (conditional_meas ..).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_mean _ (fun _ => read_bound g _)).trans_eq (Law.const ..)

end ArcRoot

end PD3
