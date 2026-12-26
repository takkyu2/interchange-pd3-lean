module

public import PD3.PortBase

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

variable {t τ : ℕ}

variable {M : ℝ}

theorem fluctuation (g : RangeOK B N J) (a : Ample B) (j₀ : j+6 ≤ J)
    (d : placed C B J j (barriers D G l K h) ψ) (c : 2*tariff B ≤ 2^k)
    (top : Moving.Top N t) (w : Tent.RangeEnd N L) (v : Thin D h p)
    (u : I × X → ℝ) (y : X) (idle : D.Idle h u) (kn : 0 ≤ K) (o : D.C.order = l ++ m)
    (F : X → ℝ) :
    ((∑ x, F x * D.potentialAt u (ψ x)) -
      (∑ x, F x) * Moving.level C (D.potentialAt u ∘ ψ) t y)^2 ≤
        testPrice C B j k 0 L (barriers D G l K h) F *
          ((8*Probe.wireLoss K p) * D.bareWork u) := by
  have q := port_tail C g a j₀ d c (D.potentialAt u) F y w top (Nat.zero_le _)
  simp only [pow_zero,Tent.truncated,Tent.kernel_one C ((Nat.zero_le _).trans_lt top.1),
    sub_self,mul_zero,sum_const_zero,sub_zero] at q
  exact q.trans (mul_le_mul_of_nonneg_left (v.wire_grid u kn o idle) (test_price_nn ..))

theorem four_parts {r x y z w a b c d W : ℝ} (e : r = x+y-z-w)
    (u : x^2 ≤ a*W) (s : y^2 ≤ b*W) (t : z^2 ≤ c*W) (v : w^2 ≤ d*W) :
    r^2 ≤ 4*(a+b+c+d)*W := by
  rw [e]
  linarith only [u,s,t,v,sq_nonneg (x-y),sq_nonneg (x+z),sq_nonneg (x+w),
    sq_nonneg (y+z),sq_nonneg (y+w),sq_nonneg (z-w)]

def effort (B j r k L t : ℕ) (K M p : ℝ) (S : Schedule I X) (h w : I → Bool)
    (O Z : Finset X) (F : X → ℝ) :=
  sumW S h 2 * (4/p) + tollCost C B j r Z S h w * meterCost B K p +
    testPrice C B j k 0 L O F * (8*Probe.wireLoss K p) +
      (∑ x, F x)^2 * netCost B j r t K M p

omit [DecidableEq I] in
theorem effort_nn (B j r k L t : ℕ) (kn : 0 ≤ K) (mn : 0 ≤ M) (hp : 0 < p)
    (S : Schedule I X) (h w : I → Bool) (O Z : Finset X) (F : X → ℝ) :
    0 ≤ effort C B j r k L t K M p S h w O Z F := by
  have tl := tollCost_nn C B j r Z S h w
  have m := meterCost_nn B kn hp
  have q := test_price_nn C B j k 0 L O F
  have n := netCost_nn B j r t kn mn hp
  unfold effort Probe.wireLoss sumW
  positivity

theorem action_bound (g : RangeOK B N J) (a : Ample B) (m₀ : j+r+7 ≤ J)
    (b : 16 ≤ B^r) (hq : 0 ≤ q) (edges : ∀ i, D.C.edge i ∈ G.edges)
    (v : routes C D B J j r l K q h ψ η)
    (sec : D.Sectioned G N f) (u : I × X → ℝ)
    (stop : ∀ z ∈ D.cut, u z = 0) (d : placed C B J j (barriers D G l K h) ψ)
    (c : 2*tariff B ≤ 2^k) (top : Moving.Top N t) (end₀ : Tent.RangeEnd N L)
    (thin : Thin D h p) (idle : D.Idle h u) (w : ∀ y, weight D.C h y ≤ M)
    (kn : 0 ≤ K) (o : D.C.order = l ++ m) :
    refreshed D f u ^ 2 ≤ 4 * effort C B j r k L t K M p D.C h D.w
      (barriers D G l K h) (canopy D G l K q (B^r) h) (D.current f) * D.bareWork u := by
  let y := D.x
  have w₁ := (redraw_bound D thin sec.1 u).trans (mul_le_mul_of_nonneg_right
    (count_sum D.C h) (mul_nonneg (div_nonneg (by norm_num) thin.positive.le) (D.bare_nonneg u)))
  have w₂ := transit_energy C D g a (by omega) b hq edges v sec u thin idle kn o
  have w₃ := fluctuation C D g a (by omega) d c top end₀ thin u y idle kn o (D.current f)
  have w₄ := net_mean C D g a (by omega) b hq edges v sec u stop d top thin idle w kn o y
  rw [← mul_assoc] at w₁ w₂ w₃
  refine four_parts ?_ w₁ w₂ w₃ w₄
  rw [redraw,transit_split]
  unfold played
  ring


theorem adjusted_bound (g : RangeOK B N J) (a : Ample B) (m₀ : j+r+7 ≤ J)
    (b : 16 ≤ B^r) (hq : 0 ≤ q) (edges : ∀ i, D.C.edge i ∈ G.edges)
    (v : routes C D B J j r l K q h ψ η)
    (sec : D.Sectioned G N f) (d : placed C B J j (barriers D G l K h) ψ)
    (c : 2*tariff B ≤ 2^k) (top : Moving.Top N t) (end₀ : Tent.RangeEnd N L)
    (thin : Thin D h p) (w : ∀ y, weight D.C h y ≤ M)
    (kn : 0 ≤ K) (o : D.C.order = l ++ m) :
    D.bareWork (D.compensator f) ≤ 16 * effort C B j r k L t K M p D.C h D.w
      (barriers D G l K h) (canopy D G l K q (B^r) h) (D.current f) := by
  have e := action_bound C D g a m₀ b hq edges v sec (D.compensator f)
    (potential_zero (D.bare_grounded thin.active) _) d c top end₀ thin
    (adjusted_idle D thin f) w kn o
  have z : 0 ≤ M := zero_le_one.trans ((one_weight ..).trans (w D.x))
  have np := effort_nn C B j r k L t kn z thin.positive D.C h D.w
    (barriers D G l K h) (canopy D G l K q (B^r) h) (D.current f)
  have r₀ := D.bare_nonneg (D.compensator f)
  by_cases r₁ : D.bareWork (D.compensator f) = 0
  · rw [r₁]
    exact mul_nonneg (by norm_num) np
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne r₀ (Ne.symm r₁))
  rw [adjusted_work D thin.active] at e ⊢
  linarith only [e]


end Conduct
end Gap

end PD3
