module

public import PD3.ResolvedView

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {S : Finset I} {ρ : Equiv.Perm I} {b c : I → R3} {u : ℝ}

open Stein Real
variable {x : (Fin k → ℝ) → ℝ} {δ : ℝ}

variable {μ ν a : ℝ} {p q : Fin k → ℝ}

def scale (μ : ℝ) (p : Fin k → ℝ) := max μ (∑ i, p i)

def profile (μ : ℝ) (p : Fin k → ℝ) : Fin k → ℝ :=
  fun i => p i / scale μ p

theorem scale_at (μ : ℝ) (p : Fin k → ℝ) : μ ≤ scale μ p := le_max_left ..

theorem scale_mass (μ : ℝ) (p : Fin k → ℝ) : ∑ i, p i ≤ scale μ p := le_max_right ..

theorem profile_norm (μ : ℝ) (b : ∀ i, 0 ≤ p i) :
    (∀ i, 0 ≤ profile μ p i) ∧ (∑ i, profile μ p i ≤ 1) := by
  have v := (sum_nonneg fun i _ => b i).trans (scale_mass μ p)
  refine ⟨fun i => div_nonneg (b i) v,?_⟩
  unfold profile
  rw [← sum_div]
  rcases v.eq_or_lt with t|t
  · rw [← t,div_zero]; exact zero_le_one
  exact (div_le_one t).mpr (scale_mass μ p)

theorem profile_unit (μ : ℝ) (b : ∀ i, 0 ≤ p i) (i : Fin k) :
    |profile μ p i| ≤ 1 := by
  obtain ⟨a,g⟩ := profile_norm μ b
  rw [abs_of_nonneg (a i)]
  exact (single_le_sum (fun j _ => a j) (mem_univ i)).trans g

theorem profile_mul (ν : ℝ) (b : ∀ i, 0 ≤ q i) (i : Fin k) :
    profile ν q i * scale ν q = q i := by
  rcases eq_or_ne (scale ν q) 0 with t|t
  · rw [t,mul_zero]
    exact (b i).antisymm ((single_le_sum (fun j _ => b j) (mem_univ i)).trans
      ((scale_mass ν q).trans_eq t))
  exact div_mul_cancel₀ _ t

theorem scale_close (r : 0 ≤ u) (a : |μ - ν| ≤ u) (b : ∀ i, |p i-q i| ≤ u) :
    |scale μ p - scale ν q| ≤ (1+k:ℝ) * u := by
  have t := sum_lip r b univ
  rw [vol,Fintype.card_fin] at t
  have z : 0 ≤ (k:ℝ)*u := by positivity
  obtain ⟨h₁,h₂⟩ := abs_le.mp a
  obtain ⟨g₁,g₂⟩ := abs_le.mp t
  have e (s t a b : ℝ) (d : s - a ≤ (1+k:ℝ)*u) (f : t - b ≤ (1+k:ℝ)*u) :
      max s t - max a b ≤ (1+k:ℝ)*u := by
    rw [sub_le_iff_le_add,max_le_iff]
    constructor <;> linarith only [d,f,le_max_left a b,le_max_right a b]
  rw [abs_le,neg_le,neg_sub]
  exact ⟨e _ _ _ _ (by linarith) (by linarith),e _ _ _ _ (by linarith) (by linarith)⟩

theorem profile_close (d : 0 < a) (e : a ≤ μ) (r : 0 ≤ u)
    (b : ∀ i, 0 ≤ q i) (v : |μ - ν| ≤ u) (g : ∀ i, |p i-q i| ≤ u) (i : Fin k) :
    |profile μ p i - profile ν q i| ≤ ((2+k:ℝ)/a) * u := by
  have t : a ≤ scale μ p := e.trans (scale_at ..)
  have z : 0 < scale μ p := d.trans_le t
  have h : (profile μ p i - profile ν q i) * scale μ p =
      p i - q i - profile ν q i * (scale μ p - scale ν q) := by
    rw [sub_mul,profile,div_mul_cancel₀ _ z.ne',mul_sub,profile_mul _ b i]; ring
  rw [div_mul_eq_mul_div,le_div_iff₀ d]
  refine (mul_le_mul_of_nonneg_left t (abs_nonneg _)).trans ?_
  rw [← abs_of_pos z,← abs_mul,h]
  refine (abs_sub ..).trans ((add_le_add (g i) ?_).trans_eq
    (show u + (1+k:ℝ)*u = (2+k:ℝ)*u by ring))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (profile_unit ν b i)).trans (scale_close r v g)


theorem fractions_sum (S : Finset I) (ρ : Equiv.Perm I) (k : ℕ) :
    ∑ i, fractions S ρ k i ≤ (S.card:ℝ) / Fintype.card I := by
  have a : Set.PairwiseDisjoint (↑(univ : Finset (Fin k)) : Set (Fin k)) (byRank S ρ k) :=
    fun _ _ _ _ h => disjoint (Fin.val_ne_of_ne h) S ρ
  have h : univ.biUnion (byRank S ρ k) ⊆ S :=
    fun _ b => by
      obtain ⟨i,_,m⟩ := mem_biUnion.mp b
      exact subset S ρ i.val m
  have e := card_le_card h
  rw [card_biUnion a] at e
  unfold fractions
  rw [← sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (Nat.cast_nonneg _)

theorem props_eq [Nonempty I] (S : Finset I) (ρ : Equiv.Perm I) (k : ℕ) :
    props S ρ k = profile ((S.card:ℝ) / Fintype.card I) (fractions S ρ k) := by
  funext i
  have e : (Fintype.card I:ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [profile,scale,max_eq_left (fractions_sum S ρ k),fractions,div_div_div_cancel_right₀ e]
  rfl

theorem fraction_nn (S : Finset I) (ρ : Equiv.Perm I) (k : ℕ) (i : Fin k) :
    0 ≤ fractions S ρ k i := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)


end Blocks

end PD3
