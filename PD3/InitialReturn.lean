module

public import PD3.InitialFiber

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)
  {x : X} {t : ℕ} {U A B : Finset X} {w v : I → Bool}

variable {F : (I → Bool) → ℝ}

theorem take_total (x : X) (t : ℕ) (U A : Finset X) (w : I → Bool)
    (H : Finset X → ℝ) :
    (∑ B, F w * ind (takeCell C x t U A B w) * H B) =
      F w * (ind (x ∉ A ∧ tip C A (region C x t U w) x w ∉ pins C A x) *
        H (region C x t U w)) := by
  rw [sum_eq_single (region C x t U w)]
  · simp only [takeCell,true_and,mul_assoc]
  · intro B _ e
    simp [ind,takeCell,e]
  simp

/-- A weighted one-gap estimate. After observing the first t legs,
stop at the first phase-zero vertex outside the enlarged region. -/
theorem initial_return (h : Initial C x t F) (p₀ : ∀ w, 0 ≤ F w) (A U : Finset X)
    (a : x ∈ U) :
    (joint p).E (fun w => F w * ind (U.card + t < (orbitIn univ (C.spatial w) x).card ∧
      Disjoint (orbitIn univ (C.spatial w) x) A)) ≤
    (joint p).E (fun w => F w * likelihood C p A (region C x t U w) x w) := by
  have y := sum_congr (s₁ := (univ : Finset (Finset X))) rfl
    (fun B _ => weighted_cell C p h U A B)
  rw [← Law.sum,← Law.sum] at y
  simp only [take_total] at y
  refine le_of_le_of_eq ((joint p).mono ?_) y
  intro w
  apply mul_le_mul_of_nonneg_left _ (p₀ w)
  by_cases b : U.card + t < (orbitIn univ (C.spatial w) x).card ∧
      Disjoint (orbitIn univ (C.spatial w) x) A
  · have n := disjoint_left.mp b.2 (self_mem _ (mem_univ x))
    have r := stopped_far C w b.2 (show x ∈ region C x t U w from mem_union_left _ a)
      ((region_card ..).trans_lt b.1)
    rw [ind_true b,ind_true ⟨n,r⟩,one_mul,lone C w b.2,ind_true rfl]
  rw [ind_false b]
  exact mul_nonneg (ind_mem _).1 (ind_mem _).1

end Gap

end PD3
