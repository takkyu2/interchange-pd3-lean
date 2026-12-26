module

public import PD3.SpectrumOpen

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

def openPrice (B j R r t τ e : ℕ) (K low : ℝ) :=
  Survey.Layout.whole B j R r t τ e K low + Survey.Layout.band B j R r t τ e K low

theorem open_pos (B j R r t τ e : ℕ) (K low : ℝ) :
    0 ≤ openPrice B j R r t τ e K low :=
  (Survey.Layout.nonnegative B j R r t τ e K low).elim add_nonneg

def unstable (D : Probe I X) (C : Chart 3 N G) (B J R r e : ℕ) (q : ℝ) (l : List I) :=
  ∃ W : Finset (I × X), W.card ≤ e ∧ ¬Frequent G r r
    (blocked C B J R ((Survey.mk D W).cloud G R q l))

theorem screen_cost (D : Probe I X) (A : Finset (I × X)) (u : A ⊆ D.P)
    (G : Ground X) (f : I → ℝ) (M : ℝ) (d τ : ℕ) :
    screenCost D.C₀.wiring D.P (coeff M d τ) (tests D G f τ) D.w D.p A =
      sumCost G M d τ ((Survey.mk D A).testCost f) := by
  have k : (Survey.mk D A).chosen = A := inter_eq_right.mpr u
  unfold sumCost Survey.testCost Survey.frozen Survey.hiddenBits Survey.stops Survey.hiddenRows
  rw [k]
  rfl

include C v a b top endp m
theorem usable_bound (A : Finset (I × X)) (u : A ⊆ D.P) (k : A.card ≤ e)
    (line : (Survey.mk D A).Usable G N r d)
    (g : ¬unstable D C B J R r e q l) {H : ℝ} (p : 0 ≤ H) :
    M * conditional D.C₀.wiring D.P (coeff M d τ) (tests D G f τ) D.w D.p A ≤
      invoice M K d τ e (vol X) (size D G f M d τ) (openPrice B j R r t τ e K low) H := by
  let E := Survey.mk D A
  have c : E.chosen.card ≤ e := (card_le_card inter_subset_right).trans k
  have w : E.Window G l h K low := ⟨v⟩
  have y : Frequent G r r (blocked C B J R (E.cloud G R q l)) :=
    of_not_not fun z => g ⟨A,k,z⟩
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := a
  obtain ⟨s,t₀⟩ := E.layout_exists C a₀ a₁ a₂ a₃ a₄ a₅ a₆ y
  have w₀ := conditional_le _ _ _ _ _ _ u v.active (coeff_pos m.positive.le d τ)
    (conserved_tests D G f τ)
  rw [screen_cost D A u] at w₀
  refine (mul_le_mul_of_nonneg_left w₀ m.positive.le).trans ?_
  have z := exposed C v b.1 m.positive.le d τ e A c
  obtain ⟨p₀,p₁⟩ := Survey.Layout.nonnegative B j R r t τ e K low
  unfold openPrice
  rw [← add_zero (Survey.Layout.whole _ _ _ _ _ _ _ _ _ + _)]
  refine z.pair m (by unfold vol; positivity) (Tent.modes_nonneg ..)
    (sq_nonneg _) p₀ p₁ le_rfl p (E.testCost f) G ?_ ?_
  · rw [zero_mul,zero_add]
    exact (t₀.whole_bound w c b top endp line).trans (le_add_of_nonneg_right p)
  intro i hi hd
  rw [zero_mul,zero_add]
  exact (t₀.band_bound w c b top endp line (endp.radius top hi).1 hd).trans
    (le_add_of_nonneg_right p)

end Spectrum
end Gap

end PD3
