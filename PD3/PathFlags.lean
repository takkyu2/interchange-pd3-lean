module

public import PD3.PathModulus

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

open Detect VectorOrder
variable {x : I → ℝ} {g : ℝ}

def flags (D : ℕ) (S : Finset I) (ρ : Perm I) (a : Fin k → I)
    (b : I → R3) (ε : ℝ) (σ : Perm I) :=
  ∑ l, ∑ d, ∑ j ∈ range (D+1),
    ind (upcross D j S ρ (a l) (fun i => b i d) ε σ)

omit [DecidableEq I] in
theorem eligible_axis (z : Eligible g K unitVec S ρ x b) (p : 0 < g) (d : Fin 3) :
    Z S (fun i => b i d) ≤ K+1 ∧ |T S (fun i => b i d)| ≤ 1/g ∧
      ∀ i, |b i d| ≤ 1/g := by
  have e := z.close d d
  have q := z.2.2
  have l : scalar (unitVec d) (unitVec d) = 1 := by rw [unit_at]; simp [unitVec,direction]
  simp only [matrix,project,isotropic,l,unit_at,mul_one,← pow_two] at e
  refine ⟨?_,?_,?_⟩
  · unfold Z; linarith only [(le_abs_self _).trans e,q]
  · have v := (project_net unitVec b S d).trans z.2.1
    simp only [project,unit_at] at v
    exact le_of_sq_le_sq (by rw [sq_abs]; exact v) (by positivity)
  intro i
  have v := (project_at unitVec b S d i).trans z.2.1
  simp only [project,unit_at] at v
  exact le_of_sq_le_sq (by rw [sq_abs]; exact v) (by positivity)

theorem flags_cost (a₀ : a ∈ launches S ρ k) (p : 6 ≤ (D:ℝ)) (q : (D:ℝ) ≤ g)
    (h : 0 < ε) (z : Eligible g K unitVec S ρ x b) :
    (shuffle S).E (flags D S ρ a b ε) ≤
      (k:ℝ) * (3*((D+1:ℕ) * (maxCost (K+1) / (D:ℝ)^2 / ε^4))) := by
  have r : 0 < (D:ℝ) := by linarith
  let M := maxCost (K+1) / (D:ℝ)^2 / ε^4
  have t : (∑ _l : Fin k, ∑ _d : Fin 3, ∑ _j ∈ range (D+1), M) =
      (k:ℝ) * (3*((D+1:ℕ)*M)) := by
    simp only [sum_const,card_range,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]
  change _ ≤ (k:ℝ) * (3*((D+1:ℕ)*M))
  rw [← t]
  unfold flags
  simp only [Law.sum]
  refine sum_le_sum fun i _ => sum_le_sum fun d _ => sum_le_sum fun j hj => ?_
  obtain ⟨o,_,e⟩ := eligible_axis z (r.trans_le q) d
  have l : ringAt ρ (a i) ⊆ S := (launch_iff.mp a₀ i).subset.trans (Blocks.subset ..)
  exact upcross_bound l p (by linarith only [q,z.1]) (Nat.le_of_lt_succ (mem_range.mp hj)) h
    (fun l _ => (e l).trans (one_div_le_one_div_of_le r q)) o

theorem flags_nn (D : ℕ) (S : Finset I) (ρ : Perm I) (a : Fin k → I)
    (b : I → R3) (ε : ℝ) (σ : Perm I) : 0 ≤ flags D S ρ a b ε σ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => (ind_mem _).1

theorem no_cross (z : flags D S ρ a b ε σ < 1) (l : Fin k) (d : Fin 3)
    (p : j ≤ D) : ¬upcross D j S ρ (a l) (fun i => b i d) ε σ := by
  intro h
  refine z.not_ge ?_
  rw [← ind_true h]
  exact le_trans (single_le_sum (f := fun j =>
    ind (upcross D j S ρ (a l) (fun i => b i d) ε σ))
      (fun _ _ => (ind_mem _).1) (mem_range.mpr (Nat.lt_succ_of_le p)))
    (le_trans (single_le_sum (f := fun d => ∑ j ∈ range (D+1),
      ind (upcross D j S ρ (a l) (fun i => b i d) ε σ))
      (fun _ _ => sum_nonneg fun _ _ => (ind_mem _).1) (mem_univ d))
      (single_le_sum (f := fun l => ∑ d, ∑ j ∈ range (D+1),
        ind (upcross D j S ρ (a l) (fun i => b i d) ε σ))
        (fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => (ind_mem _).1) (mem_univ l)))


theorem flagged (H : a ∈ launches S ρ k) (p : 0 < D) (h : 0 < ε)
    (x : ∀ d, |T S (fun i => b i d)| ≤ ε) :
    wobble D (fractions S ρ k) (sketch ρ (b ∘ σ) a) ≤
      4*ε + flags D S ρ a b ε σ := by
  by_cases z : 1 ≤ flags D S ρ a b ε σ
  · exact (le_abs_self _).trans ((wobble_light ..).trans
      (le_add_of_nonneg_of_le (by positivity) z))
  refine le_trans ?_ (le_add_of_nonneg_right (flags_nn ..))
  refine wobble_le _ (by positivity) ?_
  intro l u v d c
  refine le_trans (min_le_right ..) ?_
  have y {j : ℕ} := no_cross (j := j) (not_le.mp z) l d
  have t : ringAt ρ (a l) ⊆ S := (launch_iff.mp H l).subset.trans (Blocks.subset ..)
  rcases le_total u v with w|w
  · exact span_delta (u := u) (v := v) t p (by linarith only [(abs_le.mp c).1]) w (x d) (y (tick_le u D))
  rw [abs_sub_comm]
  exact span_delta t p (abs_le.mp c).2 w (x d) (y (tick_le v D))

end ArcRoot

end PD3
