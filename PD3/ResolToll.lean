module

public import PD3.ResolFoot
public import PD3.ConductFlow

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

variable {D} {Y : Finset (I × X)} {w : I → Bool} {a : X} {O k M : ℕ}

def excess (S : Schedule I X) (w : I → Bool) (k : ℕ) (x : X) :=
  4 * exp (-(k:ℝ)/2) * exp (Leg.count S w S.order x / 2)

omit [Fintype X] in
theorem count_excess (S : Schedule I X) (w : I → Bool) (k : ℕ) (x : X) :
    2 * Leg.count S w S.order x ≤ 2 * (k:ℝ) + excess S w k x := by
  rw [excess,mul_assoc,← exp_add]
  linarith only [add_one_le_exp (-(k:ℝ)/2 + Leg.count S w S.order x / 2)]

def longSite (σ : Equiv.Perm X) (M : ℕ) (x : X) :=
  ind (M < (orbitIn univ σ x).card)

def wideFee (S : Schedule I X) (w : I → Bool) (k M : ℕ) (x : X) :=
  (2 * (k:ℝ)) * longSite (turn S w) M x + excess S w k x

theorem wideFee_nn (S : Schedule I X) (w : I → Bool) (k M : ℕ) (x : X) :
    0 ≤ wideFee S w k M x := by
  have t : 0 ≤ longSite (turn S w) M x := (ind_mem _).1
  unfold wideFee excess
  positivity

theorem wide_toll (n : 0 < r) (b : 2*k*M ≤ r) (d : Y ∈ D.loopsAt w) :
    wide r Y * ((footprint Y).card:ℝ) ≤
      ∑ x ∈ slice D.i₀ Y, wideFee D.C w k M x := by
  let U := slice D.i₀ Y
  by_cases e : r < (footprint Y).card
  case neg =>
    rw [wide,ind_false e,zero_mul]
    exact sum_nonneg fun _ _ => wideFee_nn ..
  rw [wide,ind_true e,one_mul]
  have z := footprint_cost (D := D.wired w) (internal_iff.mp d).2 ((Nat.succ_le_of_lt n).trans_lt e)
  have h := sum_le_sum (s := U) (fun x _ => count_excess D.C w k x)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  change ((footprint Y).card:ℝ) ≤ ∑ x ∈ U, Leg.count D.C w D.C.order x at z
  have y : Cycle (turn D.C w) U :=
    (internal_iff.mp (Conduct.cycle_slice (S := D.C) (w := w) (U := insert D.x D.A) d).2).2
  have t (x) (u : x ∈ U) : longSite (turn D.C w) M x = ind (M < U.card) := by
    rw [longSite,← y.is_orbit u]
  change _ ≤ ∑ x ∈ U, _
  simp only [wideFee,sum_add_distrib,← mul_sum,
    sum_congr (s₁ := U) rfl t,sum_const,nsmul_eq_mul]
  by_cases f : M < U.card
  · rw [ind_true f]
    linarith only [h,z,Nat.cast_nonneg (α := ℝ) (footprint Y).card]
  rw [ind_false f]
  have g : 2*(k:ℝ)*U.card ≤ (footprint Y).card := by
    exact_mod_cast ((Nat.mul_le_mul_left (2*k) (not_lt.mp f)).trans b).trans e.le
  linarith only [g,h,z]


theorem toll_sum (n : 0 < r) (b : 2*k*M ≤ r) (D : Probe I X) (w : I → Bool) :
    (∑ Y ∈ D.loopsAt w, wide r Y * ((footprint Y).card:ℝ)) ≤
      ∑ x ∈ dead (turn D.C w) (insert D.x D.A), wideFee D.C w k M x := by
  rw [← internal_sum]
  refine sum_le_sum_of_injOn (slice D.i₀) ?_ (image_subset_iff.mpr fun Y h =>
    (Conduct.cycle_slice (S := D.C) (w := w) (U := insert D.x D.A) h).2)
    (fun _ h => wide_toll n b h) (fun _ _ _ => sum_nonneg fun _ _ => wideFee_nn ..)
  intro Z h Y u g
  obtain ⟨x,f⟩ := (Conduct.cycle_slice (S := D.C) (w := w) (U := insert D.x D.A) h).1
  have z := (in_slice ..).mp f
  change x ∈ slice D.i₀ Z at f
  rw [g] at f
  exact (one_cycle ((internal_iff.mp h).1 z)).unique ⟨h,z⟩ ⟨u,(in_slice ..).mp f⟩



def missedSites (σ : Equiv.Perm X) (P : Finset X) (M : ℕ) :=
  ∑ x, ind (M < (orbitIn univ σ x).card ∧ Disjoint (orbitIn univ σ x) P)

omit [DecidableEq X] in
theorem missedSites_bound (σ : Equiv.Perm X) {P Q : Finset X} (a : P ⊆ Q) (M : ℕ) :
    ∑ x ∈ dead σ Q, longSite σ M x ≤ missedSites σ P M := by
  refine le_trans (b := ∑ x ∈ dead σ Q,
    ind (M < (orbitIn univ σ x).card ∧ Disjoint (orbitIn univ σ x) P))
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (ind_mem _).1)
  intro x hx
  refine ind_mono fun e => ⟨e,disjoint_left.mpr ?_⟩
  intro y hy j
  obtain ⟨k,rfl⟩ := (mem_filter.mp hy).2
  exact disjoint_left.mp (dead_disjoint ..) (a j)
    (iterate_mem (fun z hz => (closed_dead σ Q z).mpr hz) hx k)

theorem toll_cut (n : 0 < r) (b : 2*k*M ≤ r) (D : Probe I X) (w : I → Bool)
    {P : Finset X} (a : P ⊆ insert D.x D.A) :
    (∑ Y ∈ D.loopsAt w, wide r Y * ((footprint Y).card:ℝ)) ≤
      (2*k:ℝ) * missedSites (turn D.C w) P M + ∑ x, excess D.C w k x := by
  apply (toll_sum n b D w).trans
  simp only [wideFee,sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (missedSites_bound _ a M) (by positivity))
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by unfold excess; positivity)


end Probe
end Gap

end PD3
