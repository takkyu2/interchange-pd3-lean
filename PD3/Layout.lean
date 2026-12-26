module

public import PD3.LocalPath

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


variable (C : Chart 3 N G) {q : ℝ} {s : X → X}

/-- All non-numerical conditions here refer to the visible obstacle
set, active candidates, or their selected free sites. -/
structure Layout (B J j R r : ℕ) (q : ℝ) (l : List I) (s : X → X) : Prop where
  scales : RangeOK B N J
  ample : Ample B
  lev : j ≤ J
  inner : 16 ≤ R
  outer : R ≤ r
  fits : 2*(2*r)+R ≤ B^j
  positive : 0 ≤ q
  avoid : Frequent G r r (blocked C B J R (D.cloud G R q l))
  chosen : ∀ x, port C B J R r (D.holes l) x (s x)

theorem layout_exists (g : RangeOK B N J) (a : Ample B) (k : j ≤ J)
    (b : 16 ≤ R) (o : R ≤ r) (d : 2*(2*r)+R ≤ B^j) (z : 0 ≤ q)
    (v : Frequent G r r (blocked C B J R (D.cloud G R q l))) :
    ∃ s, D.Layout C B J j R r q l s := by
  have e : Frequent G r r (blocked C B J R (D.holes l)) := by
    intro W w x hx
    obtain ⟨y,hy,d,m⟩ := v _ w x hx
    exact ⟨y,hy,d,fun t => m (blocked_mono C (D.cloud_large ..) t)⟩
  have := g.atScale k
  choose s h using port_exists C g (show 4*r < N by omega) e
  exact ⟨s,g,a,k,b,o,d,z,v,h⟩

/-- Upper errors indexed by positions, so repeated visits to idle time
layers do not affect the total price. -/
def expense (G : Ground X) (B j R r : ℕ) (l : List I) (u : I × X → ℝ) (x : X) :=
  6 * (D.nearby u G (4*r) x)^2 +
    48 * pathFactor B^2 * Grid.charge G (D.holes l) (D.potentialAt u) x (radius B j (2*r) R)

theorem expense_nonneg (G : Ground X) (B j R r : ℕ) (l : List I) (u : I × X → ℝ) (x : X) :
    0 ≤ D.expense G B j R r l u x :=
  add_nonneg (by positivity) (mul_nonneg (by positivity) (Grid.charge_nonneg ..))

def siteCost (B j R r : ℕ) (K low : ℝ) :=
  6*size (4*r)^2*((2+K)/low)+3*localLoss B j (2*r) R*(8*wireLoss K low)

def spatialLoss (B j R r : ℕ) (K low : ℝ) :=
  8*localLoss B j (2*r) R*(8*wireLoss K low)

namespace Layout
variable {D C} (u : I × X → ℝ) (v : D.Window G l h K low)
  (a : D.Layout C B J j R r q l s)

include a v in
theorem grid (k : D.Idle h u) :
    G.energy ∅ (D.potentialAt u ∘ s) ≤ spatialLoss B j R r K low * D.bareWork u := by
  have t := a.inner
  have d := a.fits
  have p := a.outer
  have b := extend_cost C (D.potentialAt u) a.scales a.ample a.lev
    (show 2*(2*r)+16 ≤ B^j by omega) t (by omega) a.chosen
  exact b.trans ((mul_le_mul_of_nonneg_left (v.wire_grid u k)
    (mul_nonneg (by norm_num) (localLoss_nonneg ..))).trans_eq (mul_assoc ..).symm)

include v in
theorem expense_bound (C : Chart 3 N G) (B j R r : ℕ) (k : D.Idle h u) :
    ∑ x, D.expense G B j R r l u x ≤ siteCost B j R r K low * D.bareWork u := by
  have f := sum_le_sum (s := univ) fun x _ => v.flux_bound u k x
  rw [← mul_sum,D.bill_sum] at f
  have c := (D.nearby_sum C u (4*r)).trans (mul_le_mul_of_nonneg_left f (sq_nonneg _))
  have w := (sum_local C (D.holes l) (D.potentialAt u) (radius B j (2*r) R)).trans
    (mul_le_mul_of_nonneg_left (v.wire_grid u k) (by unfold size; positivity))
  simp only [expense,sum_add_distrib,← mul_sum,siteCost,localLoss]
  linarith only [c,mul_le_mul_of_nonneg_left w (sq_nonneg (pathFactor B))]

end Layout

end Probe
end Gap

end PD3
