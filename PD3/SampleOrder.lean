module

public import PD3.OrderTransport

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {π τ : Equiv.Perm X} {x : I → X} {σ : Equiv.Perm I} {i j : I} {r k l : ℕ}
variable {ε L : ℝ} {μ : Law (Equiv.Perm X)}
  {F : Equiv.Perm X → Equiv.Perm I → ℝ} {W : Equiv.Perm X → ℝ}

/-- Release the restriction to configurations with isolated inactive labels. -/
theorem average_order (h : Pulse.Exchange μ r ε) (hL : 0 ≤ L)
    (b : ∀ π σ, |F π σ| ≤ L) (u : ∀ π, 0 ≤ W π) (w : Changes x r F W) :
    |μ.E (fun π => (shuffle (roster π x r)).E (F π)) -
      μ.E (fun π => F π (order π x))| ≤
      (Fintype.card I:ℝ)^3 * localCost μ r ε L x W +
      2*L * μ.prob (fun π => defect π x r) := by
  let G (π : Equiv.Perm X) := (shuffle (roster π x r)).E (F π)
  let H (π : Equiv.Perm X) := F π (order π x)
  let A (π : Equiv.Perm X) := ind (Clean π x r)
  have v (π) : |G π - H π - (A π * G π - A π * H π)| ≤ 2*L * ind (defect π x r) := by
    by_cases s : Clean π x r
    · simp only [A,ind_true s,one_mul,sub_self,abs_zero]
      exact mul_nonneg (by positivity) (ind_mem _).1
    have d : defect π x r := by by_contra z; exact s (stable_roster z).1
    simp only [A,ind_true d,ind_false s,zero_mul,sub_zero,mul_one]
    exact (abs_sub ..).trans ((add_le_add ((abs_mean _ (b π)).trans_eq (Law.const ..))
      (b ..)).trans_eq (two_mul L).symm)
  have n := abs_mean μ v
  rw [Law.sub,Law.sub,Law.sub,Law.const_mul] at n
  exact (abs_sub_le _ (μ.E (fun π => A π * G π) - μ.E (fun π => A π * H π)) 0 |>.trans
    (by rw [sub_zero]; exact (add_le_add n (shuffle_mean h hL b u w)).trans_eq (add_comm ..)))
    |>.trans' (le_of_eq (by rw [sub_zero]))

variable [Nonempty X]

omit [DecidableEq X] in
theorem defect_cost (I : Type) [Fintype I] [DecidableEq I] (π : Equiv.Perm X) (r : ℕ) :
    (batch I X).prob (fun x => defect π x r) ≤ shortage I X (2*r) +
      Fintype.card I * (Pulse.population π r - Pulse.population π (2*r)) := by
  let B (i : I) (x : I → X) := Long π (x i) r ∧ ¬Long π (x i) (2*r)
  have b (i : I) : (batch I X).prob (B i) = Pulse.population π r - Pulse.population π (2*r) := by
    let D (v : X) := ind (Long π v r ∧ ¬Long π v (2*r))
    have p (v : X) : D v = ind (Long π v r) - ind (Long π v (2*r)) := by
      by_cases k : Long π v (2*r)
      · have u : Long π v r := fun a e => k a (by omega)
        simp [D,u,k]
      simp [D,k]
    change (batch I X).E (fun x => D (x i)) = _
    rw [batch,joint_eval _ i D]
    rw [Pulse.population,Pulse.population,← Law.sub]
    exact Law.congr _ p
  have z := (batch I X).prob_le_sum univ B (A := fun x => ∃ i, B i x)
    (fun x h => by simpa using h)
  simp only [b,sum_const,card_univ,nsmul_eq_mul] at z
  refine le_trans ?_ (add_le_add (batch_touch I π (2*r)) z)
  rw [Law.prob,Law.prob,Law.prob,← Law.add]
  exact Law.mono _ fun _ => ind_or ..

def lossRate (I : Type) [Fintype I] (μ : Law (Equiv.Perm X)) (r : ℕ) :=
  shortage I X (2*r) +
    Fintype.card I * μ.E (fun π => Pulse.population π r - Pulse.population π (2*r))

theorem lossRate_le (I : Type) [Fintype I] [DecidableEq I] (μ : Law (Equiv.Perm X)) (r : ℕ) :
    (batch I X).E (fun x => μ.prob (fun π => defect π x r)) ≤ lossRate I μ r := by
  unfold Law.prob
  rw [Law.swap]
  exact (μ.mono (fun π => defect_cost I π r)).trans_eq
    (by rw [Law.add,Law.const,Law.const_mul]; rfl)

def shuffleCost (m : ℕ) (L d ε w : ℝ) :=
  (m:ℝ)^3 * (6*L*(d+ε) + 2*w) + 2*L*d

theorem sample_order (h : Pulse.Exchange μ r ε) (hL : 0 ≤ L)
    {G : (I → X) → Equiv.Perm X → Equiv.Perm I → ℝ}
    (b : ∀ x π σ, |G x π σ| ≤ L) (u : ∀ π, 0 ≤ W π) (w : ∀ x, Changes x r (G x) W) :
    |(sample I μ).E (fun z => (shuffle (roster z.1 z.2 r)).E (G z.2 z.1)) -
      (sample I μ).E (fun z => G z.2 z.1 (order z.1 z.2))| ≤
      shuffleCost (Fintype.card I) L (lossRate I μ r) ε (μ.E W) := by
  have a := abs_mean (batch I X) fun x => average_order h hL (b x) u (w x)
  simp only [localCost,Law.sub,Law.add,Law.const_mul,Law.const] at a
  rw [sample,Law.pair_E,Law.pair_E,Law.swap,Law.swap μ]
  refine a.trans ?_
  unfold shuffleCost
  have l := lossRate_le I μ r
  gcongr

end Marks

end PD3
