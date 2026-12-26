module

public import PD3.DriftFlux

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


def holes (l : List I) := univ.filter fun x => (D.i₀,x) ∈ D.unmarked ∨ ¬ D.calm l x

theorem hole_free {x : X} (b : x ∉ D.holes l) :
    (D.i₀,x) ∉ D.unmarked ∧ D.calm l x := by simpa [holes] using b

omit [Fintype X] in
theorem calm_true {x : X} (o : D.C.order = l ++ m) (b : D.calm l x)
    {j : ℕ} (d : j ≤ l.length) : D.truePerm^[j] (D.i₀,x) = (D.C₀.next^[j] D.i₀,x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply',ih (by omega),iterate_succ_apply']
    by_cases r : (D.C₀.edge (D.C₀.next^[j] D.i₀)).Touch x
    · have t := b _ (D.prefix_at o d) r
      simp [truePerm,Circuit.action,t]
    exact D.C₀.fixed _ _ _ r

theorem unlocked (o : D.C.order = l ++ m) {i : I} (g : i ∈ l)
    (b : (D.C₀.edge i).x ∉ D.holes l) (c : (D.C₀.edge i).y ∉ D.holes l) :
    i ∉ D.locked := by
  have k (x) (w : x ∉ D.holes l) : (i,x) ∉ D.unmarked := by
    obtain ⟨j,d,rfl⟩ : ∃ j < l.length, D.C₀.next^[j] D.i₀ = i := by
      rw [D.prefix_trace o] at g
      simpa [trace] using g
    rw [← D.calm_true o (D.hole_free w).2 d.le,D.same_dead]
    exact (D.hole_free w).1
  intro t
  obtain ⟨⟨a,z⟩,e,f⟩ := (exposed_iff ..).mp t
  change (if (D.C₀.edge a).Touch z then some a else none) = some i at f
  split at f
  · obtain rfl := Option.some.inj f
    rcases (show (D.C₀.edge a).Touch z from ‹_›) with rfl|rfl
    · exact k _ b e
    exact k _ c e
  contradiction

def wireLoss (K low : ℝ) := 3*((2+K)/low)+3*(1/low)

namespace Window
variable {D} (v : D.Window G l h K low) (u : I × X → ℝ)
include v

theorem crossing
    {i : I} (c : i ∉ D.locked) (d : h i = true) :
    (u (D.C₀.next i,(D.C.edge i).y) - u (i,(D.C.edge i).x))^2 ≤
      (1/low)* D.bill u (D.C.edge i).x := by
  have z := v.positive
  have y := D.heat_lower u i (D.C.edge i).x (fun _ => true)
  have k : (D.bare).perm (fun _ => true) (i,(D.C.edge i).x) =
      (D.C₀.next i,(D.C.edge i).y) := by
    change D.C₀.perm (blend (D.locked) D.w (fun _ => true)) (i,(D.C₀.edge i).x) =
      (D.C₀.next i,(D.C₀.edge i).y)
    simp [Circuit.action,blend,c]
  rw [k] at y
  rw [one_div,inv_mul_eq_div,le_div_iff₀' z]
  have a : low ≤ (D.p i).mass true := by rw [v.rates]; exact Flags.both z v.half d _
  exact (mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans (y.trans
    (single_le_sum (f := fun t => D.heatAt u (t,(D.C.edge i).x))
      (fun t _ => D.heat_nonneg u _) (mem_univ _)))

theorem wire_edge (k : D.Idle h u) {f : Bond X} (hf : f ∈ G.edges) :
    f.cost (D.holes l) (D.potentialAt u) ≤ wireLoss K low*(D.bill u f.x + D.bill u f.y) := by
  obtain ⟨m,o⟩ := v.order
  have z := v.positive
  have r := v.bound
  obtain ⟨i,g,rfl,w⟩ := v.complete.1 f hf
  let x := (D.C.edge i).x
  let y := (D.C.edge i).y
  have px := D.bill_nonneg u x
  have py := D.bill_nonneg u y
  unfold Bond.cost
  split
  next f =>
    have bx : x ∉ D.holes l := f.1
    have by' : y ∉ D.holes l := f.2
    have d := D.unlocked o g bx by'
    have p := v.crossing u d w
    have kx := (D.quiet_pair u o g (D.hole_free bx).2).1
    have ky := (D.quiet_pair u o g (D.hole_free by').2).2
    have ax := (pow_le_pow_left₀ (abs_nonneg _) kx 2).trans (v.flux_bound u k x)
    have ay := (pow_le_pow_left₀ (abs_nonneg _) ky 2).trans (v.flux_bound u k y)
    rw [sq_abs] at ax ay
    have q := three_sq (D.potentialAt u x) (D.potentialAt u y) (u (i,x)) (u (D.C₀.next i,y))
    have g := mul_nonneg (by positivity : 0 ≤ 1/low) py
    unfold wireLoss
    unfold x y at *
    linarith only [q,g,p,ax,ay]
  exact mul_nonneg (by unfold wireLoss; positivity) (add_nonneg px py)

theorem wire_grid (k : D.Idle h u) :
    G.energy (D.holes l) (D.potentialAt u) ≤ 8*wireLoss K low*D.bareWork u := by
  have z := v.positive
  have r := v.bound
  refine (sum_le_sum (fun i hi => v.wire_edge u k hi)).trans ?_
  rw [← mul_sum,mul_comm 8,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold wireLoss; positivity)
  rw [← D.bill_sum]
  exact sum_ends G _ (D.bill_nonneg u)

end Window
end Probe
end Gap

end PD3
