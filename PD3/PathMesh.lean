module

public import PD3.PathFinite

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks Marks Stein Equiv
variable {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Perm I} {S : Finset I}
  {D j k : ℕ} {u v : unitInterval} {i : I} {a : Fin k → I}
  {d : Fin 3} {b : I → R3} {ε K : ℝ}

def node (D j : ℕ) : unitInterval :=
  ⟨min ((j:ℝ)/D) 1,le_min (by positivity) zero_le_one,min_le_right ..⟩

theorem node_val (p : 0 < D) (h : j ≤ D) : (node D j:ℝ) = j/(D:ℝ) :=
  min_eq_left ((div_le_one (Nat.cast_pos.mpr p)).mpr (Nat.cast_le.mpr h))

theorem node_le (p : 0 < D) (u : unitInterval) :
    node D (tick u D) ≤ u := by
  change (node D (tick u D):ℝ) ≤ (u:ℝ)
  rw [node_val p (tick_le u D)]
  exact (div_le_iff₀ (Nat.cast_pos.mpr p)).mpr (tick_start ..)

theorem node_dist (p : 0 < D) (u : unitInterval) :
    |(u:ℝ) - node D (tick u D)| ≤ 1/(D:ℝ) := by
  have a := tick_error (Nat.cast_nonneg (α := ℝ) D) u D
  rw [div_self (Nat.cast_pos.mpr p).ne',mul_one,abs_sub_comm] at a
  rwa [node_val p (tick_le u D)]

theorem node_cap (p : 0 < D) (h : (v:ℝ) - u ≤ 1/(D:ℝ)) :
    v ≤ node D (tick u D+2) := by
  have t := (le_div_iff₀ (Nat.cast_pos.mpr p)).mp h
  refine le_min ((le_div_iff₀ (Nat.cast_pos.mpr p)).mpr ?_) v.2.2
  push_cast
  linarith only [t,tick_end u D]

theorem node_mono (D : ℕ) : Monotone (node D) :=
  fun _ _ h => min_le_min (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)) le_rfl

def span (ρ : Perm I) (i : I) (u v : unitInterval) :=
  prefixSet ρ i v \ prefixSet ρ i u

theorem span_mono (ρ : Perm I) (i : I) (u : unitInterval) : Monotone (span ρ i u) :=
  fun _ _ h => sdiff_subset_sdiff (prefix_mono ρ i h) Subset.rfl

theorem span_count (h : u ≤ v) (ρ : Perm I) (i : I) :
    ((span ρ i u v).card:ℝ) ≤ ((v:ℝ)-u)*(ringAt ρ i).card+1 := by
  rw [span,card_sdiff_of_subset (prefix_mono ρ i h),Nat.cast_sub
    (card_le_card (prefix_mono ρ i h)),prefix_card,prefix_card]
  linarith only [tick_start v (ringAt ρ i).card,tick_end u (ringAt ρ i).card]

theorem span_price (x : ringAt ρ i ⊆ S) (p : 0 < D) (q : (D:ℝ) ≤ S.card)
    (h : j ≤ D) :
    shareOf S (span ρ i (node D j) (node D (j+2))) ≤ 3/(D:ℝ) := by
  have z : node D j ≤ node D (j+2) := node_mono D (by omega)
  have g : 0 < (D:ℝ) := Nat.cast_pos.mpr p
  rw [shareOf,div_le_iff₀ (g.trans_le q)]
  refine (span_count z ρ i).trans ?_
  have l : (node D (j+2):ℝ) - node D j ≤ 2/(D:ℝ) := by
    rw [node_val p h]
    refine (sub_le_sub (min_le_left (((j+2:ℕ):ℝ) / D) 1) le_rfl).trans ?_
    push_cast
    exact le_of_eq (by ring)
  have t := mul_le_mul l (Nat.cast_le.mpr (card_le_card x))
    (Nat.cast_nonneg _) (by positivity)
  have y : 1 ≤ 1/(D:ℝ) * S.card := by rwa [one_div,one_le_inv_mul₀ g]
  exact (add_le_add t y).trans_eq (by ring)

end ArcRoot

end PD3
