module

public import PD3.ForceField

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


namespace Window
variable {D} (v : D.Window G l h K low)
include v

theorem slit_total (g : X → ℝ) (n : ∀ x, 0 ≤ g x) :
    ∑ z ∈ D.slit h univ, g z.2 ≤ K * ∑ x, g x := by
  let Z := D.slit h univ
  rw [← sum_fiberwise Z Prod.snd (fun z => g z.2),mul_sum]
  apply sum_le_sum
  intro x _
  let T := (Flags.incident D.C x).filter fun i => h i = true
  have d : Z.filter (fun z => z.2 = x) ⊆ T.image (fun i => (i,x)) := by
    rintro ⟨i,y⟩ a
    obtain ⟨b,r⟩ := mem_filter.mp a
    change y = x at r
    subst y
    obtain ⟨_,l,w⟩ := (D.in_slit _ _).mp b
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,l⟩,w⟩,rfl⟩
  have q : ((Z.filter fun z => z.2 = x).card:ℝ) ≤ K :=
    (Nat.cast_le.mpr ((card_le_card d).trans card_image_le)).trans (v.complete.2 x)
  refine (sum_le_card_nsmul _ _ (g x) ?_).trans ?_
  · intro z a
    rw [(mem_filter.mp a).2]
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right q (n _)

theorem slit_volume :
    ((D.slit h univ).card:ℝ) ≤ K * vol X := by
  simpa [vol,mul_comm] using v.slit_card univ

theorem candidates :
    ((univ.filter fun i => h i = true).card:ℝ) ≤ K * vol X := by
  have d : (univ.filter fun i => h i = true) ⊆ (D.slit h univ).image Prod.fst := by
    intro i hi
    refine mem_image.mpr ⟨(i,(D.C.edge i).x),?_,rfl⟩
    exact (D.in_slit ..).mpr ⟨mem_univ _,Or.inl rfl,(mem_filter.mp hi).2⟩
  exact (Nat.cast_le.mpr ((card_le_card d).trans card_image_le)).trans v.slit_volume

theorem vanishing_source (f : I → ℝ) (g : X → ℝ) {z : I × X}
    (a : z ∉ D.slit h univ) : D.source f g z = 0 := by
  obtain ⟨i,x⟩ := z
  exact v.forced_skip _ i x fun e => a ((D.in_slit ..).mpr ⟨mem_univ _,e⟩)

omit [DecidableEq X] [Fintype X] in
theorem inactive (i : I) : 0 < (D.p i).mass false ∧ (D.p i).mass true ≤ (D.p i).mass false := by
  have a := v.positive
  have b := v.half
  rw [v.rates]
  cases e : h i <;>
    simp [Flags.rates,e,Law.coin_true a.le (show low ≤ 1 by linarith),
      Law.coin_false a.le (show low ≤ 1 by linarith),Law.coin_true le_rfl zero_le_one,
      Law.coin_false le_rfl zero_le_one]
  constructor <;> linarith

end Window
end Probe
end Gap

end PD3
