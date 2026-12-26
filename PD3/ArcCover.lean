module

public import PD3.ArcClock

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Grid

section
variable {X : Type} [DecidableEq X] (π : X → X) (T : Finset X) (t d : ℕ)

/-- Cover a test by all short cycles and d freely chosen arcs,
including both ends. A singleton is allowed as a degenerate arc. -/
def covered : Prop :=
  ∃ F : Finset X, F.card ≤ d ∧ ∀ x ∈ T,
    ¬ Long π x t ∨ ∃ y ∈ F, ∃ j ≤ t, π^[j] y = x

def missesFrom (y : X) : Finset X :=
  T.filter fun x => ¬ soon π T t x ∧ ∃ j ≤ t, π^[j] y = x

theorem singleton_miss (y : X) : (missesFrom π T t y).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx z hz
  obtain ⟨xt,a,j,hj,rfl⟩ := mem_filter.mp hx
  obtain ⟨zt,b,k,hk,rfl⟩ := mem_filter.mp hz
  rcases lt_trichotomy j k with h|h|h
  · exact False.elim (a ⟨k-j-1,by omega,by
      rw [← iterate_add_apply,show k-j-1+1+j = k by omega]; exact zt⟩)
  · rw [h]
  exact False.elim (b ⟨j-k-1,by omega,by
    rw [← iterate_add_apply,show j-k-1+1+k = j by omega]; exact xt⟩)

theorem covered_count (h : covered π T t d) : T.card - d ≤ nearCount π T t := by
  obtain ⟨F,hF,p⟩ := h
  have hs : T.filter (fun x => ¬ soon π T t x) ⊆ F.biUnion (missesFrom π T t) := by
    intro x hx
    obtain ⟨xt,a⟩ := mem_filter.mp hx
    rcases p x xt with e|⟨y,hy,k,hk,j⟩
    · exact False.elim (e (fun k hk he => a ⟨k,hk,he.symm ▸ xt⟩))
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨xt,a,k,hk,j⟩⟩
  have e := (card_le_card hs).trans (card_biUnion_le_card_mul F _ 1
    (fun y _ => singleton_miss π T t y))
  have a := T.card_filter_add_card_filter_not (soon π T t)
  unfold nearCount
  omega
end

theorem covered_meas (s : ℝ) (n : ℕ) (T : Finset (Site 3)) (t d : ℕ) :
    MeasurableSet {ω : Ω | covered (box s n ω) T t d} :=
  measurable_event s n (fun π => covered π T t d)

/-- Uniformly over the choice of the arcs *after* looking at the clocks.
There is no factor for the number of possible starting sites or lengths. -/
theorem cover_tail :
    ∃ (s₀ δ : ℝ) (B m : ℕ), 0 < s₀ ∧ 0 < δ ∧ 4096 * δ < 1 ∧ 100000 ≤ B ∧ 0 < m ∧
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, s₀ ≤ s → ∀ T : Finset (Point 3 n),
      Sparse (ground 3 n (by decide)) B 2 T → ∀ t d : ℕ,
      (t:ℝ) * (1024*(max m T.card:ℕ)/δ) ≤ V n / 2 →
      let b := T.card - d
      (law 3 s).real {ω : Ω | covered (box s n ω) (T.image Subtype.val) t d} ≤
        (T.card.choose b:ℝ) * (δ * T.card / b) ^ b := by
  obtain ⟨s₀,δ,B,m,a,c,e,f,g,h,_⟩ := crowd_tail
  refine ⟨s₀,δ,B,m,a,c,e,f,g,?_⟩
  filter_upwards [h] with n hn
  intro s hs T ht t d hv b
  refine le_trans ?_ (hn s hs T ht b t hv)
  refine measureReal_mono ?_
  intro ω hω
  have u := covered_count (box s n ω) (T.image Subtype.val) t d hω
  rwa [card_image_of_injective _ Subtype.val_injective] at u

end PD3
