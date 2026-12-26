module

public import PD3.Cross

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Current Parts
namespace Contact

variable {X : Type} [DecidableEq X] [Fintype X] {π τ : Equiv.Perm X}
  {P U V : Finset X} {x y a b : X} {W : X → X → ℝ}

def small (π : Equiv.Perm X) (P : Finset X) (g : ℕ) :=
  ∀ a ∈ P, (inputs π P a).card ≤ g

variable {g : ℕ}

theorem Network.avg_sum (h : Network W) (s : small π P g) (v : 2*(g:ℝ) ≤ volume π P)
    (p : 0 < volume π P) :
    ∑ i ∈ P, avgRow W π P i ≤ 16 := by
  apply le_of_mul_le_mul_right _ p
  rw [sum_mul]
  have t := h.total_bound π P
  refine le_trans (b := ∑ i ∈ P, 2*out W π P i) ?_ ?_
  · apply sum_le_sum
    intro i hi
    obtain ⟨a,b,_⟩ := h.norm π P i
    have j : ((outside π P i).card:ℝ) + (inputs π P i).card = volume π P := by
      unfold volume outside
      exact_mod_cast card_sdiff_add_card_eq_card (sub_space hi : inputs π P i ⊆ space π P)
    have z : ((inputs π P i).card:ℝ) ≤ g := Nat.cast_le.mpr (s i hi)
    rw [← a,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith) b
  rw [← mul_sum]
  unfold total at t
  linarith

theorem loss_nn (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) :
    0 ≤ loss W π P := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem Network.rect_error (h : Network W) (s : small π P g) (v : 2*(g:ℝ) ≤ volume π P)
    (p : 0 < volume π P) (u : U ⊆ P) (w : V ⊆ P) :
    |rect W π P U V - (∑ i ∈ U, avgRow W π P i)*size π P V| ≤ loss W π P + 16*g := by
  let E i j := |err W π P i j| + if j = i then avgRow W π P i * (g:ℝ) else 0
  have a i j : 0 ≤ E i j := by
    have d := (h.norm π P i).2.1
    unfold E
    split <;> positivity
  have b (i) (hi : i ∈ U) (j) (hj : j ∈ V) :
      |block W π P i j - avgRow W π P i * (inputs π P j).card| ≤ E i j := by
    unfold E
    by_cases e : i = j
    · subst j
      rw [block,ite_eq_left rfl,zero_sub,abs_neg,self_zero,abs_zero,zero_add,ite_eq_left rfl,
        abs_of_nonneg (mul_nonneg (h.norm ..).2.1 (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s i (u hi))) (h.norm ..).2.1
    rw [h.deviation (u hi) (w hj) e,ite_eq_right (Ne.symm e),add_zero]
  rw [blocks W π u w,size_sum π w,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b := ∑ i ∈ P, ∑ j ∈ P, E i j) ?_ ?_
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg u
      (fun _ _ _ => sum_nonneg fun _ _ => a _ _))
    apply sum_le_sum
    intro i hi
    rw [mul_sum,← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (b i hi)).trans
      (sum_le_sum_of_subset_of_nonneg w (fun _ _ _ => a _ _)))
  have m (i) (hi : i ∈ P) :
      ∑ j ∈ P, E i j = (∑ j ∈ P, |err W π P i j|) + avgRow W π P i * g := by
    simp [E,sum_add_distrib,hi]
  rw [sum_congr rfl m,sum_add_distrib,← sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (h.avg_sum s v p) (by positivity))

theorem comparison {A B D T L M u v e : ℝ} (p : 0 < M) (u₀ : 0 ≤ u) (u₁ : u ≤ M)
    (v₀ : 0 ≤ v) (v₁ : v ≤ M)
    (r : |A-L*v| ≤ e) (m : |B-L*M| ≤ e) (n : |B-D*u| ≤ e) (t : |T-D*M| ≤ e) :
    |A - T/M * u*v/M| ≤ 4*e := by
  have ne := p.ne'
  have x : |(B-L*M)*(v/M)| ≤ e :=
    (abs_mul ..).le.trans ((mul_le_of_le_one_right (abs_nonneg _)
      (by rw [abs_of_nonneg (div_nonneg v₀ p.le)]; exact (div_le_one p).mpr v₁)).trans m)
  have y : |(B-D*u)*(v/M)| ≤ e :=
    (abs_mul ..).le.trans ((mul_le_of_le_one_right (abs_nonneg _)
      (by rw [abs_of_nonneg (div_nonneg v₀ p.le)]; exact (div_le_one p).mpr v₁)).trans n)
  have z : |(T-D*M)*(u/M)*(v/M)| ≤ e := by
    rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg v₀ p.le),abs_of_nonneg (div_nonneg u₀ p.le)]
    exact (mul_le_of_le_one_right (by positivity) ((div_le_one p).mpr v₁)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) ((div_le_one p).mpr u₁)).trans t)
  have k : A - T/M * u*v/M =
      (A-L*v) - (B-L*M)*(v/M) + (B-D*u)*(v/M) - (T-D*M)*(u/M)*(v/M) := by
    field_simp
    ring
  rw [k]
  rw [abs_le] at r x y z ⊢
  constructor <;> linarith

theorem Network.rectangle (h : Network W) (s : small π P g) (v : 2*(g:ℝ) ≤ volume π P)
    (p : 0 < volume π P) (u : U ⊆ P) (w : V ⊆ P) :
    |rect W π P U V - rate W π P * size π P U * size π P V / volume π P| ≤
      4*(loss W π P + 16*g) := by
  have d := h.rect_error s v p u (Subset.refl P)
  have e := h.rect_error s v p (Subset.refl P) (Subset.refl P)
  rw [size_all] at d
  rw [size_all,rect_total] at e
  have m : rect W π P U P = rect W π P P U := (h.cuts π P).symm ..
  rw [m] at d
  exact comparison p (Nat.cast_nonneg _) (size_le π u) (Nat.cast_nonneg _) (size_le π w)
    (h.rect_error s v p u w) d (h.rect_error s v p (Subset.refl P) u) e

end Contact

end PD3
