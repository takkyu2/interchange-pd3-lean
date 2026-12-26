module

public import PD3.PortNet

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

def siteBudget (B j : ℕ) (K p : ℝ) :=
  (8*localLoss B (j+4) (scale B j) 16)*(8*Probe.wireLoss K p)

theorem siteBudget_nn (B j : ℕ) (kn : 0 ≤ K) (z : 0 < p) :
    0 ≤ siteBudget B j K p := by
  have := localLoss_nonneg B (j+4) (scale B j) 16
  unfold siteBudget Probe.wireLoss
  positivity

theorem rough_grid (g : RangeOK B N J) (a : Ample B) (j₀ : j+4 ≤ J)
    (d : placed C B J j (barriers D G l K h) ψ)
    (v : Thin D h p) (k : D.Idle h u) (kn : 0 ≤ K) (o : D.C.order = l ++ m) :
    G.energy ∅ (D.potentialAt u ∘ ψ) ≤ siteBudget B j K p * D.bareWork u := by
  have b : 0 < B := by linarith [g.base]
  have w : 0 < scale B j := width_pos b (by decide) j
  have y : ∀ x, port C B J 16 (scale B j) (barriers D G l K h) x (ψ x) := by
    intro x
    obtain ⟨i,c,y,_⟩ := d x
    exact port_mono C y (G.self x).le (by rw [zero_add]; exact width_mono b 16 c)
  have t := extend_cost C (D.potentialAt u) g a j₀ (scale_fit g.base j) le_rfl
    (by omega : scale B j+1 ≤ 2*scale B j) y
  rw [siteBudget,mul_assoc]
  exact t.trans (mul_le_mul_of_nonneg_left (v.wire_grid u kn o k)
    (mul_nonneg (by norm_num) (localLoss_nonneg ..)))

def meanLoss (t : ℕ) := 2 * ((t:ℝ)^2*144 + Moving.resistanceLoss t)

theorem meanLoss_nn (t : ℕ) : 0 ≤ meanLoss t := by
  unfold meanLoss Moving.resistanceLoss
  positivity

include C in
theorem mean_gap (F : X → ℝ) (top : Moving.Top N t) (x y : X) :
    (Moving.level C F t y - F x)^2 ≤ meanLoss t * G.energy ∅ F := by
  have h : Moving.Thin G ({y} : Finset X) id 1 := by
    intro a r hr
    exact (card_filter_le ..).trans (by simpa using Nat.succ_le_of_lt hr)
  have w : (F y - Moving.level C F t y)^2 ≤ (t:ℝ)^2*(144*G.energy ∅ F) := by
    simpa using Moving.capacity C F top.1 h
  unfold meanLoss
  linarith only [w,Moving.resistance C F top y x,sq_nonneg (2*F y-Moving.level C F t y-F x)]

def netCost (B j r t : ℕ) (K M p : ℝ) :=
  2*(meanLoss t * siteBudget B j K p + hubCost B (j+1+r) K M p)

theorem netCost_nn (B j r t : ℕ) (kn : 0 ≤ K) (mn : 0 ≤ M) (z : 0 < p) :
    0 ≤ netCost B j r t K M p :=
  mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (meanLoss_nn _) (siteBudget_nn _ _ kn z))
    (hub_nn _ _ kn mn z))

theorem net_mean (g : RangeOK B N J) (a : Ample B) (m₀ : j+1+r+4 ≤ J)
    (b : 16 ≤ B^r) (hq : 0 ≤ q) (edges : ∀ i, D.C.edge i ∈ G.edges)
    (v : routes C D B J j r l K q h ψ η)
    (sec : D.Sectioned G N f) (u : I × X → ℝ)
    (stop : ∀ z ∈ D.cut, u z = 0) (d : placed C B J j (barriers D G l K h) ψ)
    (top : Moving.Top N t) (thin : Thin D h p) (k : D.Idle h u) (w : ∀ y, weight D.C h y ≤ M)
    (kn : 0 ≤ K) (o : D.C.order = l ++ m) (y : X) :
    ((∑ x, D.current f x) * Moving.level C (D.potentialAt u ∘ ψ) t y)^2 ≤
      (∑ x, D.current f x)^2 * netCost B j r t K M p * D.bareWork u := by
  by_cases net : ∑ x, D.current f x = 0
  · simp [net]
  obtain ⟨x,y₀⟩ := potential_pin C D g a m₀ b hq edges v sec u stop net
  have i := (v x).1
  have z := y₀.trans (hub C D g (show η x+1+r ≤ j+1+r by omega) thin k w kn o x)
  have t₀ := (mean_gap C (D.potentialAt u ∘ ψ) top x y).trans (mul_le_mul_of_nonneg_left
    (rough_grid C D g a (by omega) d thin k kn o) (meanLoss_nn _))
  simp only [comp_apply] at t₀
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold netCost
  linarith only [z,t₀,sq_nonneg (Moving.level C (D.potentialAt u ∘ ψ) t y - 2*D.potentialAt u (ψ x))]

end Conduct
end Gap

end PD3
