module

public import PD3.ResolToll
public import PD3.GapMass

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


open Current.Resol

open Current.PeriodFlow Real
variable {P : Finset X} {M T O k : ℕ} {p q s : ℝ}

theorem miss_at (d : p ∈ Set.Icc 0 1) (b : M ≤ T) (U : Finset X) :
    (chooseSet X p).prob (fun P => M < U.card ∧ Disjoint U P) ≤
      ind (U.card ≤ T) - ind (U.card ≤ M) + exp (-p*T) := by
  by_cases h : U.card ≤ M
  · simp [h,h.trans b,not_lt.mpr h,Law.prob,(exp_pos _).le]
  rw [ind_false h,sub_zero]
  by_cases e : U.card ≤ T
  · rw [ind_true e]
    exact (Law.prob_mem ..).2.trans (le_add_of_nonneg_right (exp_pos _).le)
  rw [ind_false e,zero_add]
  refine ((chooseSet X p).prob_mono (B := Disjoint U) (fun _ t => t.2)).trans ?_
  rw [choose_void d.1 d.2]
  have v : (1:ℝ)-p ≤ exp (-p) := by linarith only [add_one_le_exp (-p)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr d.2) v U.card).trans ?_
  rw [← exp_nat_mul,exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (not_le.mp e).le) (neg_nonpos.mpr d.1)

variable [Nonempty X]

theorem missed_mean (d : p ∈ Set.Icc 0 1) (b : M ≤ T) (w : I → Bool) :
    let f := (D.C₀.deck D.p).smallFraction
    (chooseSet X p).E (fun P => missedSites (turn D.C w) P M) ≤
      vol X * (f T w - f M w + exp (-p*T)) := by
  intro f
  let U := orbitIn univ (D.C.spatial w)
  have v := sum_le_sum (s := univ) (fun x _ => miss_at d b (U x))
  unfold missedSites
  rw [Law.sum]
  refine v.trans_eq ?_
  rw [sum_add_distrib,sum_sub_distrib,Flags.sum_mark,Flags.sum_mark,
    sum_const,nsmul_eq_mul,card_univ]
  simp only [f,Deck.smallFraction,companions_eq,U,← sub_div]
  rw [mul_add,mul_div_cancel₀ _ (vol_pos X).ne']
  rfl

def missing (M : ℕ) (P : Finset X) :=
  (joint D.p).E fun w => missedSites (turn D.C w) P M

def gapMass (p : ℝ) (M T : ℕ) :=
  let f := (D.C₀.deck D.p).smallFraction
  (joint D.p).E (f T) - (joint D.p).E (f M) + exp (-p*T)

theorem missing_mean (d : p ∈ Set.Icc 0 1) (b : M ≤ T) :
    (chooseSet X p).E (D.missing M) ≤ vol X * D.gapMass p M T := by
  have h := (joint D.p).mono (D.missed_mean d b)
  simp only [Law.const_mul,Law.add,Law.const,Law.sub] at h
  unfold missing
  rw [Law.swap]
  exact h


variable (u : ∀ i, (D.p i).mass true = q) (a : 0 ≤ q) (c : q ≤ 1/128)
    (L : List (List I)) (v : ∀ l ∈ L, G.Sweep D.C.edge l) (o : D.C.order = L.flatten)
    (e : L.length*q ≤ s)
include u a c v o e

omit [Nonempty X] in
theorem excess_mean (k : ℕ) :
    (joint D.p).E (fun w => ∑ x, excess D.C w k x) ≤
      vol X * (4 * exp (64*s - (k:ℝ)/2)) := by
  simp only [excess,Law.sum,Law.const_mul]
  refine (sum_le_card_nsmul _ _ (4 * exp (64*s - (k:ℝ)/2)) (fun x _ => ?_)).trans_eq ?_
  · refine (mul_le_mul_of_nonneg_left (Leg.exponential D.C D.p u a c L v o e x)
      (by positivity : 0 ≤ 4*exp (-(k:ℝ)/2))).trans_eq ?_
    rw [mul_assoc,← exp_add]
    congr 2
    ring
  rw [nsmul_eq_mul,card_univ,vol]

omit [Nonempty X] in
theorem mean_exposure (C : Chart 3 N G) (edge : ∀ i, D.C.edge i ∈ G.edges)
    (w : H+2*r ≤ O) (d : 0 < r) (b : 2*k*M ≤ r) (t : P ⊆ insert D.x D.A) :
    (joint D.p).E (fun z => ∑ x, ind (¬ D.sheltered G x H O z)) ≤
      rateVolume H * ((2*k:ℝ) * D.missing M P + vol X * (4 * exp (64*s - (k:ℝ)/2))) := by
  have g : 0 ≤ rateVolume H := by unfold rateVolume; positivity
  have h := (joint D.p).mono (fun z => (exposure C edge w z).trans
    (mul_le_mul_of_nonneg_left (toll_cut d b D z t) g))
  rw [Law.const_mul,Law.add,Law.const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (D.excess_mean u a c L v o e k)) g)


end Probe
end Gap

end PD3
