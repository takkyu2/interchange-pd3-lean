module

public import PD3.DenseFamily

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

variable {d T : ℕ}

variable {τ : ℕ} {f : I → ℝ}
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)

include a v b top endp line

theorem global_cost :
    D.testCost f (fun _ => 1) ≤ denseLoss B j R r t K low * vol X +
      48 * Tent.dualLoss τ t * spatialLoss B j R r K low * Tent.modes G (D.current f) τ +
      144 * (anchorLoss B j R r t K low / d) * (∑ x, D.current f x)^2 := by
  let Z := fun (_ : Unit) (_ : X) => (1:ℝ)
  let u := D.response f (fun _ => 1)
  have k : D.Idle h u := v.driven_idle _
  have p : ∀ z ∈ D.cut, u z = 0 := v.driven_zero _
  have m : D.coupling f Z s = D.potentialAt u ∘ s := by
    funext x
    simp [coupling,Z,u]
  have w : D.familyWork f Z = D.bareWork u := by simp [familyWork,Z,u]
  have g := a.dense_family v b (Z := Z) (by simp [Z]) top endp (cap_global B j R r t v.bound v.positive)
    (losses B j R r t v.bound v.positive).2.1
    (div_nonneg (anchor_nonneg B j R r t v.positive v.bound) (Nat.cast_nonneg d))
    (by rw [m,w]; exact a.grid u v k)
    (by rw [m,w]; exact a.pinned_mean v u top k p line D.x)
  simpa only [Z,Fintype.sum_unique] using g

theorem local_cost (c : 0 < T) (e : 16*T ≤ N) :
    (∑ x, D.testCost f (Tent.weight G T x)) ≤ denseLoss B j R r t K low * vol X +
      48 * Tent.dualLoss τ t * (productLoss B j R r t K low * (1/T+1/d)) *
        Tent.modes G (D.current f) τ +
      144 * (128 * squareLoss B j R r t K low / N) * (∑ x, D.current f x)^2 := by
  let U := fun x => D.response f (Tent.weight G T x)
  have k : ∀ x, D.Idle h (U x) := fun _ => v.driven_idle _
  have p : ∀ x z, z ∈ D.cut → U x z = 0 := fun _ => v.driven_zero _
  have w : 2*(T-1)<N := by omega
  have d₁ := bundle_nonneg B j R r t v.bound v.positive
  have g (x) : ∑ y, Tent.weight G T y x ^ 2 ≤ 1 :=
    (Tent.columns C c w x).trans ((div_le_one (by positivity : (0:ℝ)<T)).mpr
      (by exact_mod_cast Nat.succ_le_of_lt c))
  exact a.dense_family v b g top endp (cap_local B j R r t v.bound v.positive (a.span_pos line) c)
    (mul_nonneg d₁.2 (by positivity)) (by have := d₁.1; positivity)
    (a.energy_collected v U top k p line c (by omega) w)
    (a.mean_collected v U top k p line c (by omega) w D.x)

end Layout
end Probe
end Gap

end PD3
