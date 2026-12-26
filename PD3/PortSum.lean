module

public import PD3.PortCircuit
public import PD3.FreeJump

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Current
variable (D : Probe I X) {ψ : X → X} {Z : Finset X} {l m : List I}
  {h : I → Bool} {K q : ℝ} {u : I × X → ℝ} {z : I × X}

open Probe.Layout
variable {Y : Finset (I × X)} {f : I → ℝ} {η : X → ℕ}
theorem counted_slits (g : X → ℝ) (n : ∀ x, 0 ≤ g x) :
    ∑ z ∈ D.slit h univ, g z.2 ≤ ∑ x, (Flags.count (Flags.incident D.C x) h : ℝ) * g x := by
  let Z := D.slit h univ
  rw [← sum_fiberwise Z Prod.snd (fun z => g z.2)]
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
  have q : ((Z.filter fun z => z.2 = x).card:ℝ) ≤ T.card :=
    Nat.cast_le.mpr ((card_le_card d).trans card_image_le)
  refine (sum_le_card_nsmul _ _ (g x) ?_).trans ?_
  · intro z a
    rw [(mem_filter.mp a).2]
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right q (n _)

def weight (S : Schedule I X) (h : I → Bool) (x : X) :=
  2+(Flags.count (Flags.incident S x) h:ℝ)

omit [DecidableEq I] [DecidableEq X] [Fintype X] in
theorem one_weight (S : Schedule I X) (h : I → Bool) (x : X) :
    1 ≤ weight S h x := by
  unfold weight
  linarith [Nat.cast_nonneg (α := ℝ) (Flags.count (Flags.incident S x) h)]

def transit (D : Probe I X) (f : I → ℝ) (ψ : X → X) (u : I × X → ℝ) :=
  ∑ z ∈ D.unmarkedᶜ, stepCharge D f z * D.offset ψ u z

open Real

theorem transit_bound (g : RangeOK B N J) (a : Ample B) (m₀ : j+1+r+4 ≤ J)
    (b : 16 ≤ B^r) (hq : 0 ≤ q) (edges : ∀ i, D.C.edge i ∈ G.edges)
    (v : routes C D B J j r l K q h ψ η)
    (sec : D.Sectioned G N f) (u : I × X → ℝ) :
    |transit D f ψ u| ≤ ∑ x, weight D.C D.w x * √(localTravel D G B r l K h η u x) := by
  let t x := √(localTravel D G B r l K h η u x)
  let U z := if z ∈ D.slit D.w univ then t z.2 else 0
  have d : (∑ z, U z) = ∑ z ∈ D.slit D.w univ, t z.2 := by simp [U]
  refine le_trans ?_ (le_trans d.le ((counted_slits D t (fun _ => Real.sqrt_nonneg _)).trans
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num))
      (Real.sqrt_nonneg _))))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ D.unmarkedᶜ)
    (fun z _ _ => by unfold U t; split <;> positivity))
  rw [transit,opposite_loops,← internal_sum,← internal_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun Y y => ?_)
  obtain ⟨k,c⟩ := internal_iff.mp y
  exact circuit_bound C D g a m₀ b hq edges v sec u c fun z hz =>
    mem_compl.mp ((opposite_loops (D := D)).symm ▸ k hz)


theorem transit_split (f : I → ℝ) (ψ : X → X) (u : I × X → ℝ) :
    transit D f ψ u =
      (∑ z ∈ D.unmarkedᶜ, stepCharge D f z * u z) +
      ∑ x, D.current f x * D.potentialAt u (ψ x) := by
  let φ := D.potentialAt u ∘ ψ
  have y : (∑ z, stepCharge D f z * φ (D.C.edge z.1).x) = 0 := by
    suffices (∑ z, row D.C₀.wiring (D.test f φ) D.w z) = 0 by
      simpa only [row,D.test_row,stepCharge] using! this
    exact GateCharge.total_zero D.C₀ 0 (D.weightedField f φ) D.w
  have t := sum_add_sum_compl D.unmarked (fun z => stepCharge D f z * φ (D.C.edge z.1).x)
  rw [y] at t
  have q : (∑ z ∈ D.unmarked, stepCharge D f z * φ (D.C.edge z.1).x) =
      ∑ x, D.current f x * φ x := by
    rw [D.current_eq]
    simp only [Probe.signed,deadFlow,totalFlow,row,D.test_row,stepCharge]
    rfl
  rw [q] at t
  simp only [transit,Probe.offset,mul_sub,sum_sub_distrib]
  rw [← sub_neg_eq_add]
  congr 1
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans t)

theorem transit_free (f : I → ℝ) (ψ : X → X) (u : I × X → ℝ) :
    transit D f ψ u =
      (∑ z, D.forcedRow f z * u z) + (∑ i ∈ freeHits D, f i * jumpAt D u i) +
      ∑ x, D.current f x * D.potentialAt u (ψ x) := by
  rw [transit_split,dropped_free]


end Conduct
end Gap

end PD3
