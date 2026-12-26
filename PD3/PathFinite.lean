module

public import PD3.PathTransport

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

theorem finite_transform (hs : 0 < s) (t : 0 < theta 3 s) (a₀ : Ranked s)
    (p₀ : admissible m R) (bu : BatchSmall (fun q => budgetAvg s R (logRank q)))
    (ex : ExcessLimit s K R) (re : Rearranged s R) (hK : 0 ≤ K) :
    PathFourier s K := by
  intro k l r u ζ α β
  let M := Blocks.size (isotropic K ζ)
  let A := response (theta 3 s) α l M
  let C := fee (Fin l) M
  let f (n : ℕ) (ω : Ω) := wave (theta 3 s) r u (isotropic K ζ) α β (shares s n ω k)
  let E (n : ℕ) := A * |theta 3 s - Nm s n / V n| + (C + bandwidth l M) * (1/logSide n)
  have m₀ := size_nn (isotropic K ζ)
  have b : 0 ≤ A := response_nn α l t m₀
  have c : 0 ≤ C := fee_nn _ m₀
  have d : 0 ≤ bandwidth l M := bandwidth_nn l m₀
  have fi (n : ℕ) : Integrable (f n) (law 3 s) := by
    have z : Measurable (fun ω => shares s n ω k) :=
      Measurable.of_eval fun i => share_meas s n i.val
    exact (integrable_const (1:ℝ)).mono'
      ((wave_cont t).measurable.comp z).aestronglyMeasurable
      (ae_of_all _ fun _ => by rw [norm_eq_abs]; exact wave_abs _)
  have z : Tendsto E atTop (𝓝 0) := by
    have w := ((a₀.mass hs).const_sub (theta 3 s)).abs
    simpa only [sub_self,abs_zero,mul_zero,zero_add] using
      (w.const_mul A).add ((logSide_top.const_div_atTop 1).const_mul (C + bandwidth l M))
  have q := logSide_top.eventually (eventually_gt_atTop 0)
  have y := radius_pos ζ
  have x := slope_nn α
  have h : 0 ≤ vol (Fin l) * Blocks.radius ζ + slope α := by unfold vol; positivity
  refine transport_limit (X := fun n => testAt s n k (read (oscTest r u ζ α β)))
    (Y := fun n => ∫ ω, f n ω ∂law 3 s) ?_ z (path_expected a₀ t hK r u ζ α β)
  refine transport (ζ := ζ) hs t a₀ p₀ bu ex re slow_log q h osc_light osc_stable b c
    ?_ fi (fun _ _ => wave_abs _) ?_
  · filter_upwards [q] with n l₀
    unfold E
    positivity
  refine Eventually.of_forall fun q => ?_
  filter_upwards [logSide_top.eventually (eventually_ge_atTop 1),logRank_pos q]
    with n v l₀ ω y η p h
  let _ : Nonempty (Fin (logRank q n)) := ⟨⟨0,l₀⟩⟩
  exact wave_resolved p h v t m₀ (size_bound _)

theorem FDD.ends (h : FDD s K) : RankedEnds s K := by
  intro k φ
  let P : C((Fin k → ℝ) × (Fin k → R3), Fin k → ℝ × R3) :=
    ⟨fun a i => (a.1 i,a.2 i),by fun_prop⟩
  let Q : C(Observation k, Fin k → ℝ × R3) :=
    ⟨fun o i => ((o i).1,(o i).2 1),by fun_prop⟩
  simp_rw [← endpoints_law s _ k φ]
  refine (h k k id (fun _ => 1) (φ.compContinuous P)).congr' (Eventually.of_forall fun n => ?_)
  exact observation_bcf s n (φ.compContinuous Q)

theorem grid_equivalence : ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, 0 ≤ K →
    (RankedEnds s K ↔ FDD s K) := by
  obtain ⟨s₀,_,init⟩ := ranked_and_mass
  filter_upwards [rearrangement,excess_limit,eventually_ge_atTop s₀,eventually_gt_atTop 0]
    with s y e j hs
  obtain ⟨R,m,p,_,a,c,g,w⟩ := y
  obtain ⟨_,t,h,_⟩ := init s j
  exact fun K hk => ⟨fun z => finite_dim
    (finite_transform hs t h p c (e m R p a K ((w K hk).mp z)) g hk),FDD.ends⟩

end ArcRoot

end PD3
