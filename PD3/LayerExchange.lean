module

public import PD3.PhysicalExchange
public import PD3.Toggle

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Two Splice
namespace Pulse

variable {X : Type} [Fintype X] [DecidableEq X] {μ : Law (Equiv.Perm X)} {r : ℕ}
  {ε L : ℝ} {x y : X}

section
variable {Y : Type} [Fintype Y]

def sheet (a b t : ℝ) := ind (t ∈ Set.Ioc a b)

theorem sheet_int (a b : ℝ) : Integrable (sheet a b) ∧
    (∫ t, sheet a b t) = max (b-a) 0 := by
  have h : sheet a b = (Set.Ioc a b).indicator (1 : ℝ → ℝ) := by
    ext t; simp [sheet,ind,Set.indicator]
  rw [h,integrable_indicator_iff measurableSet_Ioc,integral_indicator_one measurableSet_Ioc,
    Real.volume_real_Ioc]
  exact ⟨integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top), rfl⟩

theorem layers (ν : Law Y) (f a b : Y → ℝ) (ab : ∀ i, a i ≤ b i) :
    Integrable (fun t => ν.E (fun i => f i * sheet (a i) (b i) t)) ∧
    (∫ t, ν.E (fun i => f i * sheet (a i) (b i) t)) =
      ν.E (fun i => f i * (b i-a i)) := by
  let F (i : Y) (t : ℝ) := ν.mass i * (f i * sheet (a i) (b i) t)
  have hi (i : Y) (_ : i ∈ univ) : Integrable (F i) :=
    (((sheet_int _ _).1.const_mul _).const_mul _)
  refine ⟨integrable_finsetSum _ hi, (integral_finsetSum _ hi).trans ?_⟩
  refine sum_congr rfl fun i _ => ?_
  unfold F
  rw [integral_const_mul,integral_const_mul,(sheet_int _ _).2,
    max_eq_left (sub_nonneg.mpr (ab _))]

theorem layers_bound (ν : Law Y) (f g w : Y → ℝ) (B T : ℝ) (ht : 0 ≤ T)
    (hg : ∀ i, g i ∈ Set.Icc 0 T) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ t ∈ Set.Ioc 0 T, |ν.E (fun i => f i * sheet 0 (g i) t)| ≤
      B + ν.E (fun i => sheet (g i-w i) (g i) t)) :
    |ν.E (fun i => f i * g i)| ≤ T * B + ν.E w := by
  obtain ⟨fi,fe⟩ := layers ν f (fun _ => 0) g (fun i => (hg i).1)
  obtain ⟨wi,we⟩ := layers ν (fun _ => 1) (fun i => g i-w i) g
    (fun i => sub_le_self _ (hw i))
  simp only [one_mul,sub_sub_cancel,sub_zero] at fi fe wi we
  let H (t : ℝ) := ν.E fun i => f i * sheet 0 (g i) t
  let J (t : ℝ) := ν.E fun i => sheet (g i-w i) (g i) t
  have m (t : ℝ) : |H t| ≤ sheet 0 T t * B + J t := by
    by_cases z : t ∈ Set.Ioc 0 T
    · rw [sheet,ind_true z,one_mul]
      exact h t z
    have u (i : Y) : t ∉ Set.Ioc 0 (g i) :=
      fun k => z ⟨k.1,k.2.trans (hg i).2⟩
    have q : H t = 0 := by simp only [H,sheet,ind_false (u _),mul_zero,Law.const]
    rw [q,abs_zero,sheet,ind_false z,zero_mul,zero_add]
    exact ν.nonneg_E fun i => (ind_mem _).1
  have p : |∫ t, H t| ≤ ∫ t, |H t| := by simpa using norm_integral_le_integral_norm H
  rw [← fe,← we]
  refine (p.trans (integral_mono fi.abs (((sheet_int 0 T).1.mul_const B).add wi) m)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add ((sheet_int 0 T).1.mul_const B) wi,integral_mul_const,(sheet_int 0 T).2,
    sub_zero,max_eq_left ht]

end

/-- Approximate antisymmetry, paid at the original permutation. The error
may depend on the whole original configuration, even when the cut is chosen
after that configuration has been observed. -/
theorem Exchange.approx (h : Exchange μ r ε)
    (test : Equiv.Perm X → Prop) (x y : X)
    (ready : ∀ π, test π → Ready π r x y)
    (F W : Equiv.Perm X → ℝ) (hL : 0 ≤ L)
    (bd : ∀ π, |F π| ≤ L) (hw : ∀ π, 0 ≤ W π)
    (van : ∀ π, ¬test π → F π = 0)
    (miss : Equiv.Perm X → Prop)
    (locality : ∀ π, test π → ¬miss π → ∀ (τ : Equiv.Perm X) i j, i < r → j < r →
      Flip π τ (π^[i] x) (π^[j] y) → test τ ∧ |F τ + F π| ≤ W π) :
    |μ.E F| ≤ 3 * L * (μ.prob miss + ε) + μ.E W := by
  let a (π : Equiv.Perm X) := ind (test π) * Two.charge π r x y
  let g (π : Equiv.Perm X) := L + a π * F π
  have sm (π) : |a π| ≤ 1 := by
    unfold a
    rw [abs_mul,abs_of_nonneg (ind_mem _).1]
    exact (mul_le_of_le_one_right (ind_mem _).1 (charge_bound ..)).trans (ind_mem _).2
  have ag (π) : a π * g π = L * a π + F π := by
    by_cases t : test π
    · have p : a π = 1 ∨ a π = -1 := by
        by_cases o : Same π x y <;> norm_num [a,t,Two.charge,ready π t,o]
      rcases p with p|p <;> simp [g,p,add_comm]
    simp [a,t,van π t]
  have span (π) : g π ∈ Set.Icc 0 (2*L) := by
    have q := (abs_le.mp (show |a π * F π| ≤ L by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (sm _)).trans (bd _)))
    exact ⟨by unfold g; linarith,by unfold g; linarith⟩
  have alt (π τ : Equiv.Perm X) (i j : ℕ) (hi : i < r) (hj : j < r)
      (p : test π) (q : test τ) (z : Flip π τ (π^[i] x) (π^[j] y)) :
      a τ = -a π := by
    obtain ⟨d,u,v⟩ := (ready_iff ..).mp (ready π p)
    have c : Cut π τ {x,y} x y i j := ⟨by simp,by simp,d,hi.le.trans u,hj.le.trans v,z⟩
    simp only [a,ind_true p,ind_true q,one_mul,charge_neg c (ready π p) (ready τ q)]
  have plain := h test x y ready a sm (fun π t => by simp [a,t]) alt miss
    (fun π p n τ i j u v z => (locality π p n τ i j u v z).1)
  have main : |μ.E (fun π => a π * g π)| ≤ 2*L*(μ.prob miss + ε) + μ.E W := by
    apply layers_bound μ a g W _ _ (by positivity) span hw
    intro t ht
    let D (π) := t ∈ Set.Ioc (g π-W π) (g π)
    refine le_trans (h (fun π => test π ∧ t ∈ Set.Ioc 0 (g π)) x y
      (fun π p => ready π p.1) _ ?_ ?_ ?_ (fun π => miss π ∨ D π) ?_) ?_
    · intro π
      rw [abs_mul,sheet,abs_of_nonneg (ind_mem _).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ind_mem _).2).trans (sm π)
    · intro π p
      by_cases u : test π
      · rw [sheet,ind_false (show t ∉ Set.Ioc 0 (g π) from fun m => p ⟨u,m⟩),mul_zero]
      simp [a,u]
    · intro π τ i j hi hj p q z
      rw [sheet,sheet,ind_true p.2,ind_true q.2,alt π τ i j hi hj p.1 q.1 z,neg_mul]
    · intro π p n τ i j hi hj z
      obtain ⟨q,l⟩ := locality π p.1 (not_or.mp n).1 τ i j hi hj z
      have u : t ≤ g π - W π := le_of_not_gt fun v => n (.inr ⟨v,p.2.2⟩)
      refine ⟨q,ht.1,u.trans ?_⟩
      have c : a π * (F τ + F π) ≤ W π := (le_abs_self _).trans (by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (sm _)).trans l)
      unfold g
      rw [alt π τ i j hi hj p.1 q z]
      linarith
    · rw [add_right_comm,Law.prob,Law.prob,← Law.add]
      exact add_le_add (μ.mono fun π => ind_or ..) le_rfl
  simp only [ag,Law.add,Law.const_mul] at main
  have p := abs_sub (L * μ.E a + μ.E F) (L * μ.E a)
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hL] at p
  linarith [mul_le_mul_of_nonneg_left plain hL]

end Pulse

end PD3
