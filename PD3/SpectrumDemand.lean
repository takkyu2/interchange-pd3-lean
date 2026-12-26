module

public import PD3.SpectrumBalance

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {D : Probe I X} {l : List I} {h : I → Bool} {f : I → ℝ}
  {q : ℝ} {s : X → X}
open Probe Probe.Layout
variable (C : Chart 3 N G) (v : D.Window G l h K low) (a : proper N B J j R r q)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (m : Fits M N d)

def price (N B j R r t τ e : ℕ) (K low : ℝ) :=
  sealedPrice N B j R r t τ K low + openPrice B j R r t τ e K low

theorem price_pos (N B j R r t τ e : ℕ) (K low : ℝ) :
    0 ≤ price N B j R r t τ e K low :=
  add_nonneg (sealed_pos ..) (open_pos ..)

omit [DecidableEq I] [Fintype I] in
theorem supported (r₀ : r ≤ d) (space : 4 * lengthNeeded e d < N)
    (line : Gap.diagonal C (lengthNeeded e d) ⊆ insert D.x D.A) :
    D.PinSpan G N r d := by
  have a : d ≤ lengthNeeded e d := by
    have : 2*d+1 ≤ lengthNeeded e d := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  exact D.line_span C r₀ (by omega) ((image_mono (fun i => C.proj (axis i)) (range_mono (show
    2*d+1 ≤ 2*lengthNeeded e d+1 by omega))).trans line)

include C v a b top endp m

/-- The error in the finite moment comparison admits a deterministic
volume bound and two indicators defined on the actual observation. -/
theorem demand_bound {n : ℕ} (space : 4 * lengthNeeded e d < N) (r₀ : r ≤ d)
    (line : Gap.diagonal C (lengthNeeded e d) ⊆ insert D.x D.A)
    (x : weight n τ e (price N B j R r t τ e K low) ≤ M) :
    demand D.C₀.wiring D.P (coeff M d τ) (tests D G f τ) D.w D.p
      (D.openCloud C B J R r q l) e n ≤
    balance n d τ e (vol X) K M (price N B j R r t τ e K low)
      (¬intact h (D.openCloud C B J R r q l) D.w)
      (unstable D C B J R r e q l) := by
  obtain ⟨A,k,w⟩ := exists_max_image (groups D.P e)
    (conditional D.C₀.wiring D.P (coeff M d τ) (tests D G f τ) D.w D.p)
    (groups_ne D.P e)
  obtain ⟨u,u₁⟩ := mem_filter.mp k
  have z := opened_bound C v a b top endp m A (mem_powerset.mp u) u₁ space r₀ line
  have y := sealed_bound C v a b top endp m (supported C r₀ space line) e
  exact demand_cap _ _ _ _ _ _ _ _ _ (coeff_pos m.positive.le _ _)
    (balance_pos _ _ _ _ _ m.positive.le (price_pos ..) (by unfold vol; positivity) _ _)
    (fun T h h₁ => w T (mem_filter.mpr ⟨mem_powerset.mpr h,h₁⟩))
    (absorb m.positive (size_pos D G f m.positive.le d τ) x y z)

end Spectrum
end Gap

end PD3
