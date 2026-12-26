module

public import PD3.PathExcess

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
  {a : Fin k → I} {b : I → R3} {p : Fin k → ℝ} {M e d g : ℝ}

variable {x : I → ℝ} {F : Reader k}

open Separation
variable {η : ℝ} {m j : ℕ} {R : ℕ → ℕ} {ω : Ω} {y : I → Point 3 n}

open Gap Gap.Wind Pulse
variable {A B L : ℝ}

def ExcessLimit (s K : ℝ) (R : ℕ → ℕ) : Prop :=
  ∀ l (ζ : Fin l → R3) (B : ℝ) (g : ℕ → ℝ), Polylog g →
    ∀ᶠ q in atTop, Tendsto (fun n =>
      avg s n (R n) (excess (I := Fin (logRank q n)) (g n) B K ζ)) atTop (𝓝 0)

theorem excess_limit : ∀ᶠ s : ℝ in atTop, ∀ m R, admissible m R → SnapMix s R →
    ∀ K, GramLimit s K R → ExcessLimit s K R := by
  filter_upwards [eventually_gt_atTop 0,high_small,Marks.total_small,few_small]
    with s hs i j c
  intro m R h f K a l ζ B g p
  have t := (((i R).add (j m R h f)).mul (slow_const 3)).mul
    (((slow_const 2).mul (p.pow 2)).mul (slow_const (Blocks.radius ζ^2)))
  filter_upwards [t.limit,(c m R h g p).limit,
    gauge_limit (ζ := ζ) (fun _ _ => a _ _)] with q y z w
  have r := ((z.const_mul 2).add y).add (w.const_mul (B+2))
  simp only [mul_zero,zero_add] at r
  refine r.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [(excess_mean (I := Fin (logRank q n)) hs n (R n) (g n) B K ζ).2,
    peak_eq hs,VectorOrder.total_eq hs,← mul_add (3:ℝ)]

theorem avg_nonneg {t : Test I} (h : ∀ S ρ x b, 0 ≤ t S ρ x b) (s : ℝ) (n m : ℕ) :
    0 ≤ avg s n m t := integral_nonneg fun _ => Law.nonneg_E _ fun _ => h ..

theorem qualified_mean [Nonempty I] {f : Ω → ℝ} {t : Test I}
    (hs : 0 < s) (a : 0 < η) (b₀ : (m:ℝ)/V n ≤ η)
    (c : 0 ≤ A) (v : 0 ≤ B) (w : 0 < g) (d : 0 ≤ e)
    (fi : Integrable f (law 3 s)) (fm : ∀ ω, |f ω| ≤ 1)
    (tm : VectorOrder.Small t 1)
    (j : ∀ ω y, resolved s n m k η ω y → qualified g K ζ s n m ω y →
      |view s n m t ω y - f ω| ≤ A * samplingError s n m ω y + e +
        B * view s n m (gaugeSum K ζ) ω y) :
    max (|avg s n m t - ∫ ω, f ω ∂law 3 s| - e) 0 ≤
      2 * (∫ ω, crowd s k η n ω ∂law 3 s) +
      (A + 2/min 1 η) * (∫ ω, Marks.budget I s n m ω ∂law 3 s) +
      avg s n m (excess (I := I) g B K ζ) := by
  let l (ω : Ω) (y : I → Point 3 n) := view s n m t ω y - f ω
  let u (ω : Ω) (y : I → Point 3 n) := e + view s n m (excess g B K ζ) ω y
  have p : ∀ ω y, |l ω y| ≤ 2 := fun ω y =>
    (abs_sub ..).trans ((add_le_add (tm ..) (fm ω)).trans_eq (by norm_num))
  have q : ∀ ω y, 0 ≤ u ω y := fun _ _ => add_nonneg d (excess_nn v ..)
  have j₀ (ω) (y) (r : resolved s n m k η ω y) :
      |l ω y| ≤ A * samplingError s n m ω y + u ω y := by
    by_cases h : qualified g K ζ s n m ω y
    · refine (j ω y r h).trans ?_
      rw [add_assoc]
      exact add_le_add le_rfl (add_le_add le_rfl (excess_low B ..))
    exact (p ω y).trans (le_add_of_nonneg_of_le (mul_nonneg c sampling_nn)
      (le_add_of_nonneg_of_le d (excess_bad v w h)))
  have x := (excess_mean (I := I) hs n m g B K ζ).1
  have y := xRead_int tm s n m
  have h : drawMean I n l = fun ω => xRead s n m t ω - f ω := by
    funext ω; rw [drawMean]; unfold l; rw [Law.sub,Law.const]; rfl
  have h' : drawMean I n u = fun ω => e + xRead s n m (excess (I := I) g B K ζ) ω := by
    funext ω; rw [drawMean]; unfold u; rw [Law.add,Law.const]; rfl
  have z := resolve_integral a b₀ c p q j₀ (by rw [h]; exact y.sub fi)
    (by rw [h']; exact (integrable_const e).add x)
  rw [h,h',integral_sub y fi,integral_add (integrable_const _) x,integral_const,
    probReal_univ,one_smul] at z
  refine max_le (by unfold avg; linarith only [z]) ?_
  have t₀ : 0 ≤ ∫ ω, crowd s k η n ω ∂law 3 s :=
    integral_nonneg fun _ => (ind_mem _).1
  have t₁ : 0 ≤ ∫ ω, Marks.budget I s n m ω ∂law 3 s :=
    integral_nonneg fun ω => (Law.nonneg_E _ fun _ => sampling_nn).trans (sampling_mean s n m ω)
  exact add_nonneg (by positivity) (avg_nonneg (excess_nn v g K ζ) ..)

end ArcRoot

end PD3
