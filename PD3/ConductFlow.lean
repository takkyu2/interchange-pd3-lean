module

public import PD3.ConductLower
public import PD3.FlatEnergy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}

open Current Probe
variable {p K ε : ℝ} {h w : I → Bool} {l m : List I} {S : Schedule I X} {a : I → ℝ}
  {U : Finset X} {τ : Equiv.Perm X} {u : X → X → ℝ}
open Wind
variable {q s d M t : ℝ} (P : I → Law Bool)

open Current.PeriodFlow

theorem cycle_slice {Z : Finset (I × X)}
    (h : Z ∈ internal (wire S w) (PeriodFlow.pins S U)) :
    (slice (t₀ S) Z).Nonempty ∧ slice (t₀ S) Z ∈ internal (turn S w) U := by
  obtain ⟨d,c⟩ := internal_iff.mp h
  have b : (slice (t₀ S) Z).Nonempty := by
    by_contra! k
    have f := block_closed S w c.1 (fun _ => 1)
    simp [k] at f
    exact c.2.1.ne_empty f
  obtain ⟨x,m⟩ := b
  have l : x ∈ dead (turn S w) U := by
    rw [← slice_dead S w,in_slice]
    exact d ((in_slice ..).mp m)
  obtain ⟨V,⟨v,t⟩,_⟩ := one_cycle l
  obtain ⟨Y,g,r⟩ := lift_loop S w v
  have z : Z = Y := (one_cycle (d ((in_slice ..).mp m))).unique ⟨h,(in_slice ..).mp m⟩
    ⟨g,(in_slice ..).mp (show x ∈ slice (t₀ S) Y by rw [show slice (t₀ S) Y = V from r]; exact t)⟩
  subst Y
  exact ⟨⟨x,m⟩,r.symm ▸ v⟩

theorem cycle_down (S : Schedule I X) (w : I → Bool) (U : Finset X)
    (g : I × X → I × X → ℝ) :
    deadSquares S.circuit.wiring (PeriodFlow.pins S U) g w ≤
      cycleSquares (turn S w) U (PeriodFlow.block S w (row S.circuit.wiring g w)) := by
  change cycleSquares (wire S w) (PeriodFlow.pins S U) (row S.circuit.wiring g w) ≤ _
  refine sum_le_sum_of_injOn (slice (t₀ S)) ?_ (image_subset_iff.mpr fun _ h =>
    (cycle_slice h).2) ?_ (fun _ _ _ => sq_nonneg _)
  · intro Z h Y k e
    obtain ⟨x,f⟩ := (cycle_slice h).1
    have z := (in_slice ..).mp f
    rw [e] at f
    exact (one_cycle ((internal_iff.mp h).1 z)).unique ⟨h,z⟩ ⟨k,(in_slice ..).mp f⟩
  intro Z h
  rw [block_closed S w (internal_iff.mp h).2.1]

def physicalScatter (S : Schedule I X) (a : I → ℝ) (U : Finset X) (w : I → Bool) :=
  scatter (turn S w) U (PeriodFlow.block S w (row S.circuit.wiring (GateCharge.spatial S.circuit a) w))

theorem reference_up (S : Schedule I X) (P : I → Law Bool) (U : Finset X) (a : I → ℝ) :
    (joint P).E (refEnergy S.circuit.wiring P (PeriodFlow.pins S U)
      (GateCharge.spatial S.circuit a)) ≤ 2 * (joint P).E (physicalScatter S a U) := by
  let F := GateCharge.spatial S.circuit a
  let R := PeriodFlow.pins S U
  let c := S.circuit.wiring
  have f : Conserved c F := GateCharge.conserved _ 0 _
  rw [← complete_identity P R f,← Law.const_mul,← Law.add,← Law.const_mul]
  refine (joint P).mono fun w => ?_
  have b : oneCost c R (accessible c P R) (fun _ _ => F) w ≤ deadSquares c R F w :=
    sum_le_sum fun Z _ => mul_le_of_le_one_left (sq_nonneg _) (ind_mem _).2
  have t := b.trans (cycle_down S w U F)
  unfold physicalScatter scatter arcSquares
  change arcSum (wire S w) (PeriodFlow.pins S U) F + _ ≤ _
  rw [arc_project S w U F]
  have v : 0 ≤ ∑ x ∈ U, tailFlow (turn S w) U (PeriodFlow.block S w (row c F w)) x ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  exact (show ∀ a b c : ℝ, b ≤ c → 0 ≤ a → a+2*b ≤ 2*(c+a) by intros; linarith) _ _ _ t v


theorem reference_physical (S : Schedule I X) (M : ℝ) (hq : 0 ≤ q) (hp : 0 < p)
    (b : q ≤ p) (c : p ≤ 1) (un : ∀ i, (P i).mass true = q) (a : I → ℝ) :
    (experiment I X M q p).E (referenceMean S a p) ≤
      2*(rateLaw X P M).E (fun o => physicalScatter S a o.1 o.2) := by
  rw [← marginal hq hp b c P un M (fun o => physicalScatter S a o.1 o.2),
    experiment,Law.pair_E,Law.pair_E,← Law.const_mul]
  refine Law.mono _ fun U => ?_
  rw [flags_E,flags_E,← Law.const_mul]
  exact Law.mono _ fun h => reference_up S (Flags.rates p h) U a


end Conduct
end Gap

end PD3
