module

public import PD3.EstimatePrice
public import PD3.CrashPrice
public import PD3.FloorScale
public import PD3.Tune

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid Toth34.Slots Gap Gap.Canopy Two
namespace Pulse

set_option synthInstance.maxSize 512
variable {B J j j₀ R k g r n : ℕ} {s d t low : ℝ} {P : Profile B}

open Real
variable {a m : ℝ} {W : ℕ}

theorem Exchange.mono {X : Type} [Fintype X] [DecidableEq X] {μ : Law (Equiv.Perm X)}
    {ε ε' : ℝ} (h : Exchange μ r ε) (q : ε ≤ ε') :
    Exchange μ r ε' := by
  intro test x y a F f v c miss o
  exact (h test x y a F f v c miss o).trans (by gcongr)

/-- Deterministic choice of the exchange radius, independent of s. -/
theorem scaled (b : 100000 ≤ B) (P : Profile B)
    (dt : P.a.δ = 1/t^104) (cost : Costs B P.n t s d) (hs : 8*P.s.u ≤ s)
    (ls : 1 ≤ s) :
    ∀ᶠ n in atTop, Exchange (spatialLaw s n) (window B n) (205/base B n) := by
  have tp : 0 ≤ t := by linarith [cost.1]
  have sp : 0 < s := by linarith
  have dp := duration_pos cost.2.1
  have rad : 16 ≤ B^P.n := by
    have a : (16:ℝ) ≤ (B^P.n:ℕ) := by linarith [cost.2.2.2.1]
    exact_mod_cast a
  have l := base_top (B := B) (by omega)
  have w : 0 < period B := by linarith [big_period b]
  filter_upwards [level_ok b P.a,marks_range b P.a,local_laws b P,
    floor_scale b P cost.2.1,decay b P.a,big_cover b w P.a,
    eventually_ge_atTop (B^P.n),V_limit.eventually (eventually_ge_atTop (t^103)),
    l.eventually (eventually_ge_atTop 512),l.eventually (eventually_ge_atTop (1+32*s)),
    l.eventually (eventually_ge_atTop (2/duration d)),
    l.eventually (eventually_ge_atTop (2/(32*s))),
    l.eventually (eventually_ge_atTop (((2*B^P.n+1:ℕ):ℝ)^3)),
    l.eventually (eventually_ge_atTop (oscFactor B (B^P.n)))] with
      n g h e fl z c n₀ v q k d₁ d₂ k₁ k₂
  obtain ⟨_,_,j,x⟩ := base_powers g.1
  obtain ⟨l₁,l₂,l₃,l₄,l₅⟩ := window_pre (by linarith : 2 ≤ base B n) x
  obtain ⟨j₁,j₂,y₁,y₂,y₃⟩ := e
  have p : 1 ≤ base B n := by linarith
  have pos : 0 < window B n := by
    exact_mod_cast (by linarith only [q,l₁] : (0:ℝ) < window B n)
  have den := (show 1 ≤ V n / base B n ^ 2 by
    simpa using allow p x (i := 0) (j := 2) (by decide)).trans fl.1
  have half : 1 / base B n^10 ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact (show 2 ≤ base B n by linarith).trans (by
      simpa using pow_le_pow_right₀ p (by decide : 1 ≤ 10))
  have u : B^P.n ≤ side n := n₀.trans (Nat.le_add_right ..)
  refine (physical_exchange g.1 g.2 dt cost u j₁ j₂ rad y₁ y₂ y₃
    (by positivity) half pos l₃ den hs).mono ?_
  have loss := loss_price q x k fl.2 h.2
    (le_trans (by positivity : 0 ≤ base B n ^ 99) h.1) k₁ k₂ j
  exact estimate_price q x fl.1 l₂ l₅ h.2 (outage_price q x tp v h.1 l₄ c z)
    (budget_price q x loss (tiny_sample q x dp sp d₁ d₂ z))

/-- This is simultaneous over all bounded tests, all pairs and all permitted
choices of boundary event. No conditioning on the geometry of the cycles. -/
theorem exchange (b : 100000 ≤ B) (a : Ample B) (z : 8^111 ≤ B) :
    ∀ᶠ s : ℝ in atTop, ∀ᶠ n in atTop,
      Exchange (spatialLaw s n) (window B n) (205/base B n) := by
  filter_upwards [Gap.adapt b a z,eventually_ge_atTop 1] with s h l
  obtain ⟨P,t,d,hs,dt,c⟩ := h
  exact scaled b P dt c hs l

end Pulse

end PD3
