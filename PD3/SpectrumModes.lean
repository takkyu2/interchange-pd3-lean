module

public import PD3.SpectrumLocal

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

def base (K : ℝ) (d τ : ℕ) := (τ+1:ℝ)*(27*K*d)^2

def Bound (K M : ℝ) (d τ e : ℕ) (V S Y Z : ℝ) :=
  M*Y ≤ M*(base K d τ * V) + 2*(e+1:ℝ)*S ∧ Z ≤ 2*(e+1:ℝ)*S

variable (C : Chart 3 N G) (v : D.Window G l h K low) (b : ∀ i, |f i| ≤ 1)
  (p : 0 ≤ M) (d τ e : ℕ)
include v b p C

theorem bands (U : Finset (I × X)) (J₀ : X → ℝ)
    (a : ∀ g : X → ℝ, (∑ x, J₀ x*g x) = totalFlow D.C₀.wiring (D.test f g) U D.w)
    (k : quad (coeff M d τ) (flow D.C₀.wiring (tests D G f τ) D.w U) ≤
      2*(e+1:ℝ)*size D G f M d τ) :
    Bound K M d τ e (vol X) (size D G f M d τ) (Tent.modes G J₀ τ) ((∑ x, J₀ x)^2) := by
  let F (g : X → ℝ) := totalFlow D.C₀.wiring (D.test f g) U D.w ^ 2
  change sumCost G M d τ F ≤ _ at k
  constructor
  · have u := missing G p τ F (sq_nonneg _)
      (show 0 ≤ (27*K*d)^2*vol X by unfold vol; positivity)
      (fun i _ m => local_band v b U C (by positivity) m)
    unfold Tent.modes Tent.band
    simp only [a]
    rw [base,mul_assoc (τ+1:ℝ)]
    exact u.trans (add_le_add le_rfl k)
  have w := (sumCost_ge G p d τ F (fun _ => sq_nonneg _)).trans k
  simpa only [F,← a,mul_one] using w

theorem closed :
    Bound K M d τ e (vol X) (size D G f M d τ)
      (D.totalModes G f τ D.w) (D.largeMode f D.w) := by
  refine bands C v b p d τ e D.unmarked (D.current f) (D.current_eq f) ?_
  have z := coeff_pos (X := X) p d τ
  exact (le_add_of_nonneg_right
    (cycles_pos D.C₀.wiring D.P (tests D G f τ) D.w z)).trans
    ((le_add_of_nonneg_right (arcs_pos D.C₀.wiring D.P (tests D G f τ) D.w z)).trans
      (le_mul_of_one_le_left (size_pos D G f p d τ) (by linarith [Nat.cast_nonneg (α := ℝ) e])))

theorem exposed (A : Finset (I × X)) (k : (Survey.mk D A).chosen.card ≤ e) :
    Bound K M d τ e (vol X) (size D G f M d τ)
      (Tent.modes G ((Survey.mk D A).current f) τ) ((∑ x, (Survey.mk D A).current f x)^2) :=
  bands C v b p d τ e _ _ ((Survey.mk D A).current_eq f)
    (observed_square _ _ _ _ _ (coeff_pos p d τ) (Survey.mk D A).choice k)

end Spectrum
end Gap

end PD3
