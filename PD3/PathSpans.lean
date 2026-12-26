module

public import PD3.PathMesh
public import PD3.ShuffleVariance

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

open MaxBlock
variable {w : I → ℝ} {t : unitInterval} {U : ℝ}

def pieces (ρ : Perm I) (i : I) (u v : unitInterval) : Finset (Finset I) :=
  univ.filter fun B => ∃ t, u ≤ t ∧ t ≤ v ∧ B = span ρ i u t

theorem piece_mem {B : Finset I} :
    B ∈ pieces ρ i u v ↔ ∃ t, u ≤ t ∧ t ≤ v ∧ B = span ρ i u t := by
  rw [pieces,mem_filter,and_iff_right (mem_univ _)]

theorem pieces_chain (ρ : Perm I) (i : I) (u v : unitInterval) :
    nested (pieces ρ i u v) := by
  intro B b C c
  obtain ⟨s,_,_,rfl⟩ := piece_mem.mp b
  obtain ⟨t,_,_,rfl⟩ := piece_mem.mp c
  exact (le_total s t).imp (fun h => span_mono ρ i u h) (fun h => span_mono ρ i u h)

theorem piece_sub (ρ : Perm I) (i : I) (u v : unitInterval) :
    ∀ B ∈ pieces ρ i u v, B ⊆ span ρ i u v := by
  intro B h
  obtain ⟨t,_,e,rfl⟩ := piece_mem.mp h
  exact span_mono ρ i u e

def upcross (D j : ℕ) (S : Finset I) (ρ : Perm I) (i : I) (w : I → ℝ) (ε : ℝ) (σ : Perm I) :=
  crosses (pieces ρ i (node D j) (node D (j+2))) (adjusted S w) ε σ

theorem upcross_bound (x : ringAt ρ i ⊆ S) (p : 6 ≤ (D:ℝ)) (q : (D:ℝ) ≤ S.card)
    (h : j ≤ D) (g : 0 < ε) (z : ∀ l ∈ S, |w l| ≤ 1/(D:ℝ)) (o : Z S w ≤ U) :
    (shuffle S).E (fun σ => ind (upcross D j S ρ i w ε σ)) ≤
      maxCost U / (D:ℝ)^2 / ε^4 :=
  max_price p q (sdiff_subset.trans ((prefix_in ..).trans x))
    (span_price x (Nat.cast_pos (α := ℝ) |>.mp (by linarith)) q h)
    (pieces_chain ρ i _ _) (piece_sub ρ i _ _) g z o

theorem span_move (x : ringAt ρ i ⊆ S) (a : u ≤ t) (c : t ≤ v)
    (f : ¬crosses (pieces ρ i u v) (adjusted S w) ε σ) :
    |pay w (prefixSet ρ i t) σ - pay w (prefixSet ρ i u) σ| ≤ ε + |T S w| := by
  have h : |pay (adjusted S w) (span ρ i u t) σ| ≤ ε :=
    not_lt.mp fun y => f ⟨_,piece_mem.mpr ⟨t,a,c,rfl⟩,y⟩
  have j : |pay w (span ρ i u t) σ| ≤ ε + |T S w| := by
    rw [adjusted_pay] at h
    have y := part_unit (show span ρ i u t ⊆ S from sdiff_subset.trans ((prefix_in ..).trans x))
    rw [← sub_add_cancel (pay w (span ρ i u t) σ) (shareOf S (span ρ i u t) * T S w)]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    exact add_le_add h (mul_le_of_le_one_left (abs_nonneg _) y)
  have y : pay w (span ρ i u t) σ + pay w (prefixSet ρ i u) σ =
      pay w (prefixSet ρ i t) σ := sum_sdiff (prefix_mono ρ i a)
  rwa [← y,add_sub_cancel_right]

theorem span_delta (x : ringAt ρ i ⊆ S) (p : 0 < D)
    (h : (v:ℝ) - u ≤ 1/(D:ℝ)) (l : u ≤ v) (g : |T S w| ≤ ε)
    (e : ¬upcross D (tick u D) S ρ i w ε σ) :
    |pay w (prefixSet ρ i u) σ - pay w (prefixSet ρ i v) σ| ≤ 4*ε := by
  have a := node_le p u
  have c := node_cap p h
  refine (abs_sub_le _ (pay w (prefixSet ρ i (node D (tick u D))) σ) _).trans ?_
  rw [abs_sub_comm _ (pay w (prefixSet ρ i v) σ)]
  linarith only [g,span_move x a (l.trans c) e,span_move x (a.trans l) c e]

end ArcRoot

end PD3
