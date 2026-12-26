module

public import PD3.WireResistance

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


variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}


variable {t : ℕ}


variable {b : ℝ}

include a v in
theorem damping_bound (f : fixedPin D C B J R q l) (m : Moving.Top N t) (p : 0 ≤ b)
    (x y : I × X) : D.damp b y x ≤ 2*pointLoss B j R r t K low := by
  let g := D.damp b y
  have w : 0 ≤ g x := nonneg (D.bare_grounded v.active) p _ _ _
  have d := (losses B j R r t v.bound v.positive).2.2
  rcases w.eq_or_lt with u|u
  · change g x ≤ _
    rw [← u]
    positivity
  let h := fun z => min (g x) (g z)
  have s (z) (e : z ∈ D.cut) : h z = 0 := min_eq_right (by rwa [show g z = 0 from
    v.damp_zero p _ _ e]) |>.trans (v.damp_zero p _ _ e)
  have z : D.bareWork h ≤ 2*g x := truncation (D.bare_grounded v.active) p _ _ w
  have k := a.uniform v h f m (v.damp_min p y _) s x
  rw [show h x = g x from min_self _,pow_two] at k
  apply le_of_mul_le_mul_right _ u
  exact (k.trans (mul_le_mul_of_nonneg_left z d)).trans_eq (by ring)

include a v in
theorem inverse_bound (f : fixedPin D C B J R q l) (m : Moving.Top N t)
    (x y : I × X) :
    entry D.bare D.p D.cut x y ≤ 2*pointLoss B j R r t K low := by
  have e := resolvent (D.bare_grounded v.active) (le_refl (0:ℝ)) D.base x y
  rw [zero_mul,sub_eq_zero] at e
  rw [e]
  exact a.damping_bound v f m le_rfl x y

include a v in
theorem diagonal_sum (f : fixedPin D C B J R q l) (m : Moving.Top N t) :
    ∑ z ∈ D.base, entry D.bare D.p D.cut z z ≤
      vol X * (2 * pointLoss B j R r t K low) := by
  refine (sum_le_card_nsmul _ _ _ (fun z _ => a.inverse_bound v f m z z)).trans_eq ?_
  rw [nsmul_eq_mul,base,card_face,card_univ,vol]

end Layout
end Probe
end Gap

end PD3
