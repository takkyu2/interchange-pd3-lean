module

public import PD3.CoarseExit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

variable {J : Finset I}

omit [Fintype I] in
theorem local_arrival (h : ∀ i ∉ S, σ i = i) (u : i ∈ S) (J : Finset I) :
    arrival σ J i = arrival σ (J ∩ S) i := by
  have stable (j : I) (v : j ∈ S) : σ j ∈ S := by
    by_contra l
    exact l ((σ.injective (h _ l)).symm ▸ v)
  by_cases a : i ∈ J
  · simp [arrival,a,u]
  have t (k : ℕ) : σ^[k] (σ i) ∈ S := by
    induction k with
    | zero => exact stable i u
    | succ k ih => rw [iterate_succ_apply']; exact stable _ ih
  have r (k) : σ^[k] (σ i) ∈ J ∩ S ↔ σ^[k] (σ i) ∈ J := by simp [t k]
  have q : Live σ (J ∩ S) i ↔ Live σ J i := exists_congr r
  rw [arrival,ite_eq_right a,arrival,ite_eq_right (mt (fun e => (mem_inter.mp e).1) a)]
  by_cases v : Live σ J i
  · have l : lag σ (J ∩ S) i = lag σ J i :=
      le_antisymm (lag_le ((r _).mpr v.mem)) (lag_le ((r _).mp (q.mpr v).mem))
    rw [exit_tip v,exit_tip (q.mpr v),Current.tip,Current.tip,l]
  rw [exit_none.mpr v,exit_none.mpr (mt q.mp v)]

omit [Fintype I] in
theorem idle_arrival (e : σ i = i) (d : arrival σ J i = some j) : i = j := by
  by_cases a : i ∈ J
  · simpa [arrival,a] using d
  have l : ¬Live σ J i := by
    rintro ⟨k,u⟩
    rw [e,iterate_fixed e] at u
    exact a u
  rw [arrival,ite_eq_right a,exit_none.mpr l] at d
  contradiction

theorem collect_in (h : ∀ i ∉ S, σ i = i) (u : i ∈ S) (J : Finset I) (f : I → ℝ) :
    collect univ J f σ i = collect S (J ∩ S) f σ i := by
  have k : collect S (J ∩ S) f σ i = collect S J f σ i :=
    sum_congr rfl fun _ e => by rw [local_arrival h e J]
  rw [k]
  symm
  refine sum_subset (subset_univ _) fun j _ a => ?_
  rw [ind_false (fun d => a ((idle_arrival (h j a) d).symm ▸ u)),zero_mul]

theorem collect_out (h : ∀ i ∉ S, σ i = i) (u : i ∈ J \ S) (f : I → ℝ) :
    collect univ J f σ i = f i := by
  obtain ⟨b,e⟩ := mem_sdiff.mp u
  rw [collect,sum_eq_single_of_mem i (mem_univ _)]
  · simp [arrival,b]
  intro j _ l
  have k : arrival σ J j ≠ some i := by
    intro a
    by_cases r : j ∈ S
    · rw [local_arrival h r J] at a
      exact e (mem_inter.mp (arrived a)).2
    exact l (idle_arrival (h j r) a)
  rw [ind_false k,zero_mul]

theorem collect_parts (h : ∀ i ∉ S, σ i = i) (J : Finset I) (f : I → ℝ) (H : ℝ → ℝ) :
    ∑ i ∈ J, H (collect univ J f σ i) =
      (∑ i ∈ J ∩ S, H (collect S (J ∩ S) f σ i)) + ∑ i ∈ J \ S, H (f i) := by
  rw [← sum_inter_add_sum_sdiff J S]
  exact congrArg₂ (·+·)
    (sum_congr rfl fun _ a => congrArg H (collect_in h (mem_inter.mp a).2 J f))
    (sum_congr rfl fun _ a => congrArg H (collect_out h a f))

variable {X : Type} [Fintype X] [DecidableEq X] {τ : Perm X}
  {P Q : Finset X} {z : X} {w : I → X}

variable {r : ℕ}

theorem actual_net (d : Clean τ w r) (J : Finset I) (m θ : ℝ) (f : X → ℝ)
    (u : ∑ x, f x = 0) :
    let S := roster τ w r
    normalized S (J ∩ S) (J \ S) m θ (received τ w f) (order τ w) =
      θ*m*(∑ x ∈ dead τ (J.image w), f x)^2 := by
  intro U
  rw [normalized_eq]
  have h := collect_parts d.2 J (received τ w f) id
  simp only [id_eq] at h
  change T J _ = T _ _ + T _ _ at h
  rw [← h,full_net d.1 τ J f u,neg_sq]

theorem actual_energy (d : Clean τ w r) (J : Finset I) (f : X → ℝ) :
    let S := roster τ w r
    joined S (J ∩ S) (J \ S) (received τ w f) (order τ w) =
      arcSquares τ (J.image w) f := by
  intro U
  rw [joined,energy,Z,Z,← collect_parts d.2 J (received τ w f) (fun z => z^2)]
  exact full_sum d.1 τ J f fun z => z^2

end Coarse
end Marks

end PD3
