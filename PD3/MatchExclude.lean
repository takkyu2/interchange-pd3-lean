module

public import PD3.MatchBlur

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

open Wind CurrentBand
variable {h : ℕ} {β σ δ ε : ℝ} {ok : Both n t s m → Prop}

theorem reach_prob (u : Funded A β ρ l) {b : ℝ} (j : 1 ≤ b) (K : ℕ) :
    (rooted (lot n s ρ A.p m)).prob (fun x => ¬short A l K x) ≤ allowance b / b^K := by
  have y : 0 < b := zero_lt_one.trans_le j
  rw [le_div_iff₀ (by positivity),Law.prob,← Law.mul_const]
  refine (Law.mono _ fun x => ?_).trans (localTax_mean u y.le)
  by_cases q : short A l K x
  · rw [ind_false (not_not.mpr q),zero_mul]
    exact zero_le_one.trans (tax_one _ y.le)
  rw [ind_true q,one_mul]
  obtain ⟨w,v⟩ := not_imp.mp q
  exact (pow_le_pow_right₀ j (le_of_not_ge v)).trans (reach_le u.1 w j)

theorem short_center (a : Funded A β ρ l) (b : Funded A β σ L)
    (ok : Both n t s m → Prop) (H : ℕ) {j : ℝ} (p : 1 ≤ j) (k : ℕ) (z : Vec) :
    let P := team A ρ σ l L H ok
    P.prob.prob (fun x => ¬short A (P.src x).2.1 k (moveRoot z (P.src x).2.2)) ≤
      allowance j / j^k := by
  dsimp only [team,pooled]
  rw [Law.prob,half_E,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  have f {n : ℕ} {ρ : ℝ} {l : List (Indices 3 n s m)} (a : Funded A β ρ l) :
      (rooted (lot n s ρ A.p m)).prob (fun x => ¬short A l k (moveRoot z x)) ≤
        allowance j / j^k :=
    ((root_fixed _).1 z (fun x => ind (¬short A l k x))).trans_le (reach_prob a p k)
  exact (add_le_add (f a) (f b)).trans_eq (by ring)

theorem short_surrounding (a : Funded A β ρ l) (b : Funded A β σ L)
    (ok : Both n t s m → Prop) (H R K : ℕ) (z : Vec) :
    let P := team A ρ σ l L H ok
    P.prob.prob (fun x => ¬Neighbors R (short A (P.src x).2.1 K) (moveRoot z (P.src x).2.2)) ≤
      Sync.count R * (allowance 2 / 2^K) := by
  dsimp only [team,pooled]
  rw [Law.prob,half_E,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  have f {n : ℕ} {ρ : ℝ} {l : List (Indices 3 n s m)} (a : Funded A β ρ l) :
      (rooted (lot n s ρ A.p m)).prob (fun x => ¬Neighbors R (short A l K) (moveRoot z x)) ≤
        Sync.count R * (allowance 2 / 2^K) :=
    ((root_fixed _).1 z (fun x => ind (¬Neighbors R (short A l K) x))).trans_le
      (neighbors_bound _ R _ (short_prob a K))
  exact (add_le_add (f a) (f b)).trans_eq (by ring)

theorem fail_and (μ : Law Ω) (U W : Ω → Prop) :
    μ.prob (fun x => ¬(U x ∧ W x)) ≤ μ.prob (fun x => ¬U x) + μ.prob (fun x => ¬W x) := by
  rw [Law.prob,Law.prob,Law.prob,← Law.add]
  exact μ.mono fun x => by by_cases u : U x <;> by_cases w : W x <;> norm_num [u,w,ind]

def included (P : Panel Ω s m) (z : Vec) (h k K : ℕ) (C : ℝ) (x : Ω) :=
  P.keep x ∧ short P.setup (P.src x).2.1 k (moveRoot z (P.src x).2.2) ∧
  Neighbors (spanAt h+1) (short P.setup (P.src x).2.1 K) (moveRoot z (P.src x).2.2) ∧
  P.loadMean h z x ≤ C

theorem exclusion (a : Funded A β ρ l) (b : Funded A β σ L)
    (ok : Both n t s m → Prop) (H h k K : ℕ) (z : Vec) {C j : ℝ}
    (d : 0 < C) (p : 1 ≤ j) :
    let P := team A ρ σ l L H ok
    P.prob.prob (fun x => ¬P.included z h k K C x) ≤
      P.prob.prob (fun x => ¬P.keep x) + (allowance j / j^k +
        (Sync.count (spanAt h+1) * (allowance 2 / 2^K) + clockCost s A.p 1 / C)) := by
  intro P
  unfold included
  refine (fail_and _ _ _).trans (add_le_add le_rfl ((fail_and _ _ _).trans
    (add_le_add (short_center a b ok H p k z) ((fail_and _ _ _).trans (add_le_add
      (short_surrounding a b ok H _ K z) (load_excess a b ok H h z d))))))

end Panel
end Gap.Sync

end PD3
