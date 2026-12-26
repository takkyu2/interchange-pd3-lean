module

public import PD3.PowerData

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {ι : Type} [Fintype ι] (c : Wiring S G) (P : Finset S)
  (ρ : ι → ℝ) (g : ι → S → S → ℝ) (w : G → Bool)
variable (p : G → Law Bool) (good : (G → Bool) → Prop) (e : ℕ)

def radial (U : Finset S) (w : G → Bool) :=
  selected c p P good U w * (quad ρ (flow c g w U))^e

def omitted := quad ρ fun i => lost c p P good (g i) w

def traces : ι → ℝ := fun i => refFlow c p P (selected c p P good) (g i) w
def traceSize := quad ρ (traces c P g w p good)

def fullDot := signed c P ρ g w ^ e * pair ρ (closedFlow c P g w) (traces c P g w p good)

def restoredDot := ∑ C ∈ internal (c.perm w) P,
  radial c P ρ g p good e (dead (c.perm w) P \ C) w *
    pair ρ (closedFlow c P g w - flow c g w C) (flow c g w C)

omit [DecidableEq S] in
theorem held_radial (U : Finset S) :
    within (exposed c U) (radial c P ρ g p good e U) := by
  intro w v
  have f : flow c g (blend (exposed c U) w v) U = flow c g w U :=
    funext fun i => held_flow c (g i) U w v
  rw [radial,f,selected_within c p P good U w v]
  rfl

theorem radial_ok (U : Finset S) (w : G → Bool)
    (_ : Published (c.perm w) P U) (h : radial c P ρ g p good e U w ≠ 0) :
    Grounded (freeze c (exposed c U) w) p (P ∪ U) :=
  Accept.grounded (good := good) (of_not_not fun b =>
    h (by rw [radial,selected,ind_false b,zero_mul]))

omit [Fintype G] [Fintype ι] in
theorem removed_vector {C : Finset S} (h : C ∈ internal (c.perm w) P) :
    flow c g w (dead (c.perm w) P \ C) = closedFlow c P g w - flow c g w C :=
  funext fun i => flow_split c (g i) w h

/-- The radial multiplier is taken on the configurations visible
without the cycle being returned, separately for each term. -/
theorem radial_identity (a : ∀ i, Conserved c (g i)) :
    (joint p).E (fun w => fullDot c P ρ g w p good e) =
      (joint p).E (fun w => restoredDot c P ρ g w p good e) := by
  have u (i) := cross_identity (a i) (held_radial c P ρ g p good e)
    (radial_ok c P ρ g p good e)
  apply Eq.trans (b := ∑ i, ρ i * (joint p).E (fun w =>
    radial c P ρ g p good e (dead (c.perm w) P) w * deadFlow c P (g i) w *
      residualTrace c p P (g i) (dead (c.perm w) P) w))
  · simp only [← Law.const_mul,← Law.sum]
    apply Law.congr
    intro w
    rw [fullDot,pair,mul_sum]
    exact sum_congr rfl fun i _ => by
      simp only [traces,refFlow,radial,signed,closedFlow,flow,deadFlow]; ring
  simp only [u,← Law.const_mul,← Law.sum]
  apply Law.congr
  intro w
  simp only [restoredDot,pair,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun C _ => sum_congr rfl fun i _ => by
    simp only [Pi.sub_apply,closedFlow,flow,deadFlow]; ring

end Current.Moment

end PD3
