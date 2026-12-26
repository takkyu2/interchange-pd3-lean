module

public import PD3.RimDrop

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


variable {f : I → ℝ} {k T : ℕ} {x : X} {w : I → Bool}

omit [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X] in
theorem bounded_E {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) {b : ℝ}
    (e : ∀ x, 0 < μ.mass x → |f x| ≤ b) : |μ.E f| ≤ b :=
  abs_le.mpr ⟨(μ.const (-b)).symm.trans_le
    (μ.mono_on fun x k => (abs_le.mp (e x k)).1),
    (μ.mono_on fun x k => (abs_le.mp (e x k)).2).trans_eq (μ.const b)⟩

include a v

theorem layer_cost (m : Moving.Top N t) (p : fixedPin D C B J R q l)
    (b : D.Sectioned G N f) (x : X) (d : 16*k < N) (e : k < T) :
    |traceWith D.bare D.p (D.test f (Tent.layer G k x))
      (kernel D.bare D.p D.cut D.base (rate N))| ≤
    ∑ z ∈ D.slit h (ball G x T), 2*greenCost B j R r t K low *
      Tent.margin k (G.dist x (D.C.edge z.1).x) := by
  let g := D.test f (Tent.layer G k x)
  let H := dropAt D.bare D.p D.cut D.base (D.slit h (rim G x k)) (rate N)
  rw [layer_trace v C b x d]
  apply bounded_E
  intro w u
  let A := D.slit h (ball G x T)
  let F := fun z => row D.bare g w z * H (D.bare.perm w z) z
  change |∑ z, F z| ≤ _
  have r₀ : (∑ z ∈ A, F z) = ∑ z, F z := by
    apply sum_subset (subset_univ _)
    intro z _ t
    have t' : row D.bare g w z = 0 := by
      by_contra c
      exact t (v.in_support u z x k T e c).1
    simp [F,t']
  rw [← r₀]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z hz => ?_)
  unfold F
  rw [abs_mul]
  have y := a.green_nonneg v m p
  by_cases k₀ : row D.bare g w z = 0
  · rw [k₀,abs_zero,zero_mul]
    exact mul_nonneg (by positivity) (Tent.margin_nonneg ..)
  have t₀ := v.in_support u z x k T e k₀
  have s : |row D.bare g w z| ≤ 1 := by
    unfold g
    rw [row,D.test_row]
    simp only [Tent.layer,ind_true t₀.2,mul_one]
    exact (D.spatial_bound f _ _).trans (b.1 _)
  exact (mul_le_of_le_one_left (abs_nonneg _) s).trans (a.rim_drop v m p x z _
    ((D.in_slit _ _).mp hz).2.1 t₀.2)

end Layout
end Probe
end Gap

end PD3
