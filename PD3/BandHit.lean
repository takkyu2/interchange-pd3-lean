module

public import PD3.BandEnergy
public import PD3.CardDeviation

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Probe
variable {X : Type} [DecidableEq X] [Fintype X] {M U : ℕ} {ρ : ℝ}
  (σ : Equiv.Perm X) (P W : Finset X)

def clipped (σ : Equiv.Perm X) (M : ℕ) :=
  univ.filter (fun x => (orbitIn univ σ x).card ≤ M)

omit [DecidableEq X] in
theorem clip_mem (x : X) :
    x ∈ clipped σ M ↔ (orbitIn univ σ x).card ≤ M := by simp only [clipped,mem_filter,mem_univ,true_and]

theorem clip_short (x : X) : x ∈ clipped σ M ↔ ¬Long σ x M := by
  rw [clip_mem,long_iff σ.injective (fun _ _ => mem_univ _) (mem_univ x),not_lt]

theorem pin_cost (M : ℕ) (y : X) :
    (∑ x, ind (x ∈ clipped σ M ∧ y ∈ orbitIn univ σ x)) ≤ M := by
  have e (x : X) (a : y ∈ orbitIn univ σ x) :
      orbitIn univ σ y = orbitIn univ σ x := by
    rw [← orbit_fiber σ.injective (fun _ _ => mem_univ _) x] at a
    exact (mem_filter.mp a).2
  by_cases h : (orbitIn univ σ y).card ≤ M
  · refine le_trans (b := ∑ x, ind (x ∈ orbitIn univ σ y)) (sum_le_sum ?_) ?_
    · intro x _
      exact ind_mono fun u => by
        rw [e x u.2]
        exact self_mem _ (mem_univ _)
    rw [sum_ind]
    exact Nat.cast_le.mpr h
  have z (x : X) : ¬(x ∈ clipped σ M ∧ y ∈ orbitIn univ σ x) := by
    intro v
    exact h (by rw [e x v.2]; exact (clip_mem σ x).mp v.1)
  simp only [ind_false (z _),sum_const_zero,Nat.cast_nonneg]

theorem hits_total (M : ℕ) :
    (∑ x, ind (x ∈ clipped σ M ∧ Live σ P x)) ≤ P.card*(M:ℝ) := by
  refine le_trans (b := ∑ x, ∑ y ∈ P, ind (x ∈ clipped σ M ∧ y ∈ orbitIn univ σ x))
    (sum_le_sum ?_) ?_
  · intro x _
    by_cases h : x ∈ clipped σ M ∧ Live σ P x
    · obtain ⟨l,p⟩ := h.2
      apply le_trans _ (single_le_sum (f := fun y =>
        ind (x ∈ clipped σ M ∧ y ∈ orbitIn univ σ x)) (fun _ _ => (ind_mem _).1) p)
      exact ind_mono fun _ => ⟨h.1,mem_filter.mpr ⟨mem_univ _,l+1,rfl⟩⟩
    rw [ind_false h]
    exact sum_nonneg fun _ _ => (ind_mem _).1
  rw [sum_comm]
  exact (sum_le_card_nsmul _ _ (M:ℝ) (fun y _ => pin_cost σ M y)).trans_eq (nsmul_eq_mul ..)


theorem mismatch_card (M : ℕ) :
    mismatchCount (dead σ (W ∪ P)) (clipped σ M) ≤
      missedSites σ P M + (W.card + (P.card:ℝ)) * M := by
  have u : ((W ∪ P).card:ℝ) ≤ (W.card:ℝ) + P.card := by exact_mod_cast card_union_le W P
  refine le_trans ?_ (add_le_add (missedSites_bound σ (show P ⊆ W ∪ P from subset_union_right) M)
    ((hits_total σ (W ∪ P) M).trans (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg M))))
  let Q := W ∪ P
  have e : (∑ x ∈ dead σ Q, longSite σ M x) =
      ∑ x, if x ∈ dead σ Q then longSite σ M x else 0 := by
    rw [← sum_filter]; simp [dead]
  rw [e,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases g : x ∈ clipped σ M
  · by_cases h : x ∈ dead σ Q
    · rw [mismatch,ind_true h,ind_true g,sub_self,abs_zero,ite_eq_left h]
      exact add_nonneg (ind_mem _).1 (ind_mem _).1
    have l := not_not.mp (mt mem_dead.mpr h)
    rw [mismatch,ind_false h,ind_true g,ite_eq_right h,ind_true ⟨g,l⟩]
    norm_num
  · have t := not_le.mp (mt (clip_mem σ x).mpr g)
    by_cases h : x ∈ dead σ Q
    · rw [mismatch,ind_true h,ind_false g,ite_eq_left h,longSite,ind_true t]
      simpa using (ind_mem (x ∈ clipped σ M ∧ Live σ Q x)).1
    rw [mismatch,ind_false h,ind_false g,ite_eq_right h,sub_self,abs_zero,zero_add]
    exact (ind_mem _).1



variable [Nonempty X]

theorem missed_mass (h : ρ ∈ Set.Icc 0 1) (c : M ≤ U) :
    (chooseSet X ρ).E (fun P => missedSites σ P M) ≤
    vol X * (Pulse.population σ M - Pulse.population σ U + Real.exp (-ρ*U)) := by
  have j (x : X) (k : ℕ) :
      ind ((orbitIn univ σ x).card ≤ k) = 1 - ind (Long σ x k) := by
    rw [long_iff σ.injective (fun _ _ => mem_univ _) (mem_univ x)]
    rcases le_or_gt (orbitIn univ σ x).card k with y|y
    · rw [ind_true y,ind_false (not_lt.mpr y),sub_zero]
    rw [ind_false (not_le.mpr y),ind_true y,sub_self]
  have r := sum_le_sum (s := univ) (fun x _ => miss_at h c (orbitIn univ σ x))
  unfold missedSites
  rw [Law.sum]
  apply r.trans_eq
  simp only [j,sub_sub_sub_cancel_left,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,Pulse.population,uniform_E]
  rw [mul_add,mul_sub,mul_div_cancel₀ _ (vol_pos X).ne',mul_div_cancel₀ _ (vol_pos X).ne']
  rfl

theorem mismatch_E (h : ρ ∈ Set.Icc 0 1) (c : M ≤ U) :
    (chooseSet X ρ).E (fun P => mismatchCount (dead σ (W ∪ P)) (clipped σ M)) ≤
      vol X * (Pulse.population σ M - Pulse.population σ U + Real.exp (-ρ*U)) +
      (W.card + vol X * ρ) * M := by
  apply (Law.mono _ (fun P => mismatch_card σ P W M)).trans
  rw [Law.add,Law.mul_const,Law.add,Law.const,Marks.bern_count _ h.1 h.2]
  exact add_le_add (missed_mass σ h c) le_rfl



variable (A : Finset (Point 3 n))

theorem mistake_mean (h : ρ ∈ Set.Icc 0 1) (c : M ≤ U) :
    (chooseSet (Point 3 n) ρ).E (fun P => (spatialLaw s n).E (fun σ =>
      mismatchCount (dead σ (A ∪ P)) (clipped σ M))) ≤
      V n * residual s ρ n M U + (A.card + V n*ρ) * M := by
  rw [Law.swap]
  apply ((spatialLaw s n).mono (fun σ => mismatch_E σ A h c)).trans_eq
  rw [Law.add,Law.const,Law.const_mul,Law.add,Law.const,Law.sub,vol_eq,
    residual,population,population]

def absent (A : Finset (Point 3 n)) (σ : State n) := dead σ A

def cutAt (n M : ℕ) (σ : State n) := clipped σ M

def discrepancy (s ρ : ℝ) (M : ℕ) :=
  (chooseSet (Point 3 n) ρ).E (fun P =>
    ∫ ω, squared d s (absent (A ∪ P)) (cutAt n M) ω ∂law 3 s)

theorem discrepancy_bound (hs : 0 < s) (h : ρ ∈ Set.Icc 0 1) (c : M ≤ U)
    {b : ℝ} (p : 0 < b) :
    discrepancy d A s ρ M ≤ b^2 * (V n * residual s ρ n M U + (A.card + V n*ρ) * M) +
      V n * cubicCost s / b := by
  unfold discrepancy
  apply (Law.mono _ fun P => squared_bound d s (absent (A ∪ P)) (cutAt n M) hs p).trans
  rw [Law.add,Law.const,Law.const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (mistake_mean A h c) (sq_nonneg _)) le_rfl


end CurrentBand
end Gap

end PD3
