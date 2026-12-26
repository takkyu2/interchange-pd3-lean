module

public import PD3.PathQualified

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks PD3.Normal
open scoped BoundedContinuousFunction
variable {s K θ : ℝ} {k n l : ℕ} {r : Fin l → Fin k} {u : Fin l → unitInterval}
  {ζ : Fin l → R3} {α : Fin k → ℝ} {β : ℝ}

open Stein Real
variable {G : Fin l → Fin l → ℝ}

open Marks VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {b : I → R3} {p : Fin k → ℝ} {M d : ℝ}

variable {x : I → ℝ} {F : Reader k}

open Separation
variable {η : ℝ} {m j : ℕ} {R : ℕ → ℕ} {ω : Ω} {y : I → Point 3 n}

open Gap Gap.Wind Pulse
variable {A B L : ℝ}

variable {e g : ℕ → ℝ} {f : ℕ → Ω → ℝ}

/-- A cut on the number of live labels, the largest receipt and the receipt
matrix. The bound on the retained labels can have a fixed deterministic
part, which is useful for the modulus of continuity. -/
theorem transport (hs : 0 < s) (t : 0 < theta 3 s) (a₀ : Ranked s)
    (p₀ : admissible m R) (bu : BatchSmall (fun q => budgetAvg s R (logRank q)))
    (ex : ExcessLimit s K R) (re : Rearranged s R)
    (v : Polylog g) (h : ∀ᶠ n in atTop, 0 < g n)
    (hL : 0 ≤ L) (f₀ : Light F) (f₁ : Stable F L)
    (c : 0 ≤ A) (w : 0 ≤ B) (d : ∀ᶠ n in atTop, 0 ≤ e n)
    (fi : ∀ n, Integrable (f n) (law 3 s)) (fm : ∀ n ω, |f n ω| ≤ 1)
    (j₀ : ∀ᶠ q in atTop, ∀ᶠ n in atTop,
      ∀ (ω : Ω) (y : Fin (logRank q n) → Point 3 n) (η : ℝ),
        resolved s n (R n) k η ω y → qualified (g n) K ζ s n (R n) ω y →
        |view s n (R n) (randomRead F) ω y - f n ω| ≤ A * samplingError s n (R n) ω y +
          e n + B * view s n (R n) (gaugeSum K ζ) ω y) :
    ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 0) ∧ ∀ n,
      |testAt s n k (read F) - ∫ ω, f n ω ∂law 3 s| ≤ e n + z n := by
  obtain ⟨q,⟨⟨⟨u,x⟩,l₀⟩,j⟩⟩ :=
    (((bu.limit.and (ex l ζ B g v)).and (re k F L hL f₀ f₁)).and j₀).exists
  let T (n : ℕ) := avg s n (R n) (randomRead (I := Fin (logRank q n)) F)
  let H (n : ℕ) := max (|T n - ∫ ω, f n ω ∂law 3 s| - e n) 0
  have y : Tendsto H atTop (𝓝 0) := by
    apply resolve_zero (U := fun _ => A) a₀ t p₀ u
      (by simpa only [mul_zero] using u.const_mul A) x k
    intro η hη
    filter_upwards [logRank_pos q,h,d,j] with n hn g₀ e₀ b' ht
    let _ : Nonempty (Fin (logRank q n)) := ⟨⟨0,hn⟩⟩
    rw [abs_of_nonneg (le_max_right ..)]
    exact qualified_mean (k := k) (ζ := ζ) (K := K) (I := Fin (logRank q n))
      hs hη ht c w g₀ e₀ (fi n) (fm n) (scrambled_small (display_small f₀))
      (fun ω y => b' ω y η)
  have z := l₀.abs.add y
  rw [abs_zero,zero_add] at z
  refine ⟨_,z,fun n => ?_⟩
  refine (abs_sub_le _ (T n) _).trans ?_
  change _ ≤ e n + (|testAt s n k (read F) - T n| + H n)
  unfold H
  linarith only [le_max_left (|T n - ∫ ω, f n ω ∂law 3 s| - e n) (0:ℝ)]

theorem transport_limit {X Y : ℕ → ℝ} {D : ℝ}
    (h : ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 0) ∧ ∀ n, |X n - Y n| ≤ e n + z n)
    (a : Tendsto e atTop (𝓝 0)) (b : Tendsto Y atTop (𝓝 D)) :
    Tendsto X atTop (𝓝 D) := by
  obtain ⟨z,p,q⟩ := h
  have c := a.add p
  rw [zero_add] at c
  have t : Tendsto (fun n => X n - Y n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_eq_abs]; exact q n) c
  simpa only [sub_add_cancel,zero_add] using t.add b

end ArcRoot

end PD3
