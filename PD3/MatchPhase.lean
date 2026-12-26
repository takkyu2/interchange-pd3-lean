module

public import PD3.MatchCollision
public import PD3.BandHit
public import PD3.BandResidual

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool CurrentBand Probe Rewind
variable {M U : ℕ}

def cycleOf (o : draw n s m) := turn (table n s m) o.2.2

def asleep (o : draw n s m) := dead (cycleOf o) o.1

def Predict (M : ℕ) (x : Root n s m) :=
  (x.2 ∈ asleep x.1 ↔ x.2 ∈ CurrentBand.clipped (cycleOf x.1) M)

abbrev blank (n : ℕ) (s : ℝ) (m : ℕ) :=
  setting ∅ ((world n).proj 0) s m

theorem predict_sum (h : ρ ∈ Set.Icc 0 1) (c : M ≤ U)
    (hs : 0 < s) (hp : 0 < p) (z : p ≤ 1) (h₀ : 0 ≤ chance s m) (u : chance s m ≤ p) :
    (lot n s ρ p m).E (fun o => mismatchCount (asleep o) (CurrentBand.clipped (cycleOf o) M)) ≤
      V n * (blank n s m).gapMass ρ M U + V n * ρ * M := by
  let D := blank n s m
  let F (x : SampleSpace (Indices 3 n s m) (Point 3 n)) :=
    mismatchCount (dead (turn D.C x.2) x.1) (CurrentBand.clipped (turn D.C x.2) M)
  change (lot n s ρ p m).E (fun o => F (o.1,o.2.2)) ≤ _
  rw [Conduct.marginal h₀ hp u z (gates n s m) (equal_rate hs _ _) _ F,rateLaw,Law.pair_E,
    vol_eq,mul_div_cancel_right₀ _ (V_pos n).ne']
  have g (P : Finset (Point 3 n)) (w : Indices 3 n s m → Bool) :
      F (P,w) ≤ missedSites (turn D.C w) P M + P.card * (M:ℝ) := by
    simpa only [F,empty_union,card_empty,Nat.cast_zero,zero_add] using
      mismatch_card (turn D.C w) P ∅ M
  have e := D.missing_mean h c
  rw [vol_eq] at e
  refine (Law.mono _ fun P => Law.mono (joint (gates n s m)) (g P)).trans ?_
  simp only [Law.add,Law.const,Law.mul_const,Marks.bern_count _ h.1 h.2,vol_eq]
  exact add_le_add e le_rfl

theorem predict_prob (h : ρ ∈ Set.Icc 0 1) (c : M ≤ U)
    (hs : 0 < s) (hp : 0 < p) (z : p ≤ 1) (h₀ : 0 ≤ chance s m) (u : chance s m ≤ p) :
    (rooted (lot n s ρ p m)).prob (fun x => ¬Predict M x) ≤
      (blank n s m).gapMass ρ M U + ρ * M := by
  have t (o : draw n s m) (x : Point 3 n) :
      ind (¬Predict M (o,x)) =
        CurrentBand.mismatch (asleep o) (CurrentBand.clipped (cycleOf o) M) x := by
    by_cases a : x ∈ asleep o <;> by_cases b : x ∈ CurrentBand.clipped (cycleOf o) M <;>
      simp [Predict,CurrentBand.mismatch,ind,a,b]
  simp only [rooted,Law.prob,Law.pair_E,uniform_E,vol_eq,t,div_eq_mul_inv,Law.mul_const]
  rw [← div_eq_mul_inv,div_le_iff₀ (V_pos n)]
  refine (predict_sum h c hs hp z h₀ u).trans_eq ?_
  ring

end Gap.Sync

end PD3
