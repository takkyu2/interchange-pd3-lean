module

public import PD3.PortDrift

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
  {A a b p : ℝ} {E : Bond X → ℝ}

open Current
variable (D : Probe I X) {ψ : X → X} {Z : Finset X} {l m : List I}
  {h : I → Bool} {K q : ℝ} {u : I × X → ℝ} {z : I × X}

open Probe.Layout
variable {Y : Finset (I × X)} {f : I → ℝ} {η : X → ℕ}

def refreshed (f : I → ℝ) (u : I × X → ℝ) :=
  ∑ z, Current.drift D.bare D.p (D.bias f) z * u z

def played (f : I → ℝ) (u : I × X → ℝ) :=
  ∑ z ∈ D.unmarkedᶜ, stepCharge D f z * u z

def redraw (f : I → ℝ) (u : I × X → ℝ) := refreshed D f u - played D f u

theorem refreshed_eq (f : I → ℝ) (u : I × X → ℝ) :
    refreshed D f u = (∑ z, D.forcedRow f z * u z) +
      ∑ i, (D.p i).mass true * GateCharge.off D.locked f i * jumpAt D u i := by
  unfold refreshed Current.drift
  simp_rw [← Law.mul_const]
  rw [← Law.sum]
  simp only [open_sum,Law.add,Law.const,Law.sum,Law.mul_const]
  congr 1
  apply sum_congr rfl
  intro i _
  have e := joint_eval D.p i (fun b => ind (b = true))
  simpa [ind,Law.E,Fintype.sum_bool] using
    congrArg (fun a => a * GateCharge.off D.locked f i * jumpAt D u i) e

theorem played_eq (f : I → ℝ) (u : I × X → ℝ) :
    played D f u = (∑ z, D.forcedRow f z * u z) +
      ∑ i, ind (D.w i = true) * GateCharge.off D.locked f i * jumpAt D u i := by
  rw [← open_sum]
  simp only [played,stepCharge,row,D.bare_self,Probe.bias,mask]
  simp only [ite_mul,zero_mul]
  simp [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext z
  simp [Probe.unmarked]

theorem redraw_bound (v : Thin D h p) (a : ∀ i, |f i| ≤ 1) (u : I × X → ℝ) :
    redraw D f u ^ 2 ≤ candidates h * ((4/p)*D.bareWork u) := by
  let t := fun i => ((D.p i).mass true - ind (D.w i = true)) * GateCharge.off D.locked f i
  have w (i) : |t i| ≤ 1 := by
    unfold t
    rw [abs_mul]
    have x := (D.p i).bool_norm
    have b := (D.p i).nonneg true
    have c := (D.p i).nonneg false
    obtain ⟨y₁,y₂⟩ := ind_mem (D.w i = true)
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ?_
    · rw [abs_le]; constructor <;> linarith
    unfold GateCharge.off
    split
    · norm_num
    exact a i
  have e : redraw D f u = ∑ i ∈ unlocked D h, t i * jumpAt D u i := by
    rw [redraw,refreshed_eq,played_eq,add_sub_add_left_eq_sub,← sum_sub_distrib]
    simp only [← sub_mul]
    apply (sum_subset (subset_univ _) ?_).symm
    intro i _ l
    by_cases g : i ∈ D.locked
    · simp [GateCharge.off,g]
    have b : h i ≠ true := fun m => l ((in_unlocked D).mpr ⟨g,m⟩)
    have c : D.w i ≠ true := fun m => b (v.enabled v.active m)
    simp [ind_false c,v.rates,Flags.rates,b,Law.coin]
  rw [e]
  exact v.weighted_jump u w


theorem adjusted_idle (v : Thin D h p) (f : I → ℝ) : D.Idle h (D.compensator f) := by
  refine ⟨D.i₀,fun i x w _ d => ?_⟩
  have z := D.idle_correct f v.active v.rates i x w d
  have m : stepCharge D f (i,x) = 0 := by
    by_contra b
    obtain ⟨_,q,r⟩ := (D.in_slit ..).mp (fired_here D b)
    exact d ⟨q,v.enabled v.active r⟩
  change GateCharge.spatial D.C₀ f (i,x) (D.truePerm (i,x)) = 0 at m
  simpa only [Probe.correctedStep,Probe.corrected,correct,Probe.bias,mask,m,ite_self,
    zero_add,Probe.stepDiff] using! z

theorem adjusted_work (a : D.Active) (f : I → ℝ) :
    D.bareWork (D.compensator f) = 2 * refreshed D f (D.compensator f) := by
  unfold Probe.bareWork Probe.compensator refreshed
  rw [potential_work (D.bare_grounded a)]
  exact congrArg (2*·) (sum_congr rfl fun _ _ => mul_comm ..)


end Conduct
end Gap

end PD3
