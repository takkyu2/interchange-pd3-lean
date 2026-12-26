module

public import PD3.Groups

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {π τ : Equiv.Perm X} {x : I → X} {σ : Equiv.Perm I} {i j : I} {r k l : ℕ}

variable {s : ℝ} {n : ℕ} {ω : Ω}

def classAt (s : ℝ) (n : ℕ) (ω : Ω) (x : Point 3 n) :=
  orbitIn (sites 3 n) (box s n ω) x.val

theorem class_eq (s : ℝ) (n : ℕ) (ω : Ω) (x y : Point 3 n) :
    Same (physical s n ω) x y ↔ classAt s n ω y = classAt s n ω x := by
  have j := Finset.ext_iff.mp (orbit_fiber (box_inj s n ω) (box_mem s n ω) x.val) y.val
  rw [mem_filter,and_iff_right y.property] at j
  have b : y.val ∈ orbitIn (sites 3 n) (box s n ω) x.val ↔ Same (box s n ω) x.val y.val :=
    by rw [orbitIn,mem_filter,and_iff_right y.property]; rfl
  rw [b] at j
  simpa only [Same,Pulse.eq_iter,classAt] using j.symm

theorem class_prob {C : Finset Loc} (h : C ∈ loops s n ω) :
    (uniform (Point 3 n)).prob (fun x => classAt s n ω x = C) = C.card / V n := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  rw [Law.prob,uniform_E,vol_eq]
  congr 1
  unfold classAt
  rw [Finset.sum_coe_sort (sites 3 n) (fun z =>
    ind (orbitIn (sites 3 n) (box s n ω) z = orbitIn (sites 3 n) (box s n ω) x))]
  let D := (sites 3 n).filter (fun z =>
    orbitIn (sites 3 n) (box s n ω) z = orbitIn (sites 3 n) (box s n ω) x)
  have a : D = orbitIn (sites 3 n) (box s n ω) x :=
    orbit_fiber (box_inj s n ω) (box_mem s n ω) x
  calc
    _ = ∑ _z ∈ D, (1:ℝ) := by
      unfold D
      rw [sum_filter]
      exact sum_congr rfl fun z _ => by
        by_cases e : orbitIn (sites 3 n) (box s n ω) z = orbitIn (sites 3 n) (box s n ω) x <;>
          simp [e]
    _ = _ := by simp [a]

theorem equal_classes (s : ℝ) (n : ℕ) (ω : Ω) (y : Fin k → Point 3 n) (a : 0 < k) :
    ind (∀ i j, Same (physical s n ω) (y i) (y j)) =
      ∑ C ∈ loops s n ω, ind (∀ i, classAt s n ω (y i) = C) := by
  let i : Fin k := ⟨0,a⟩
  rw [sum_eq_single (classAt s n ω (y i))]
  · apply congrArg ind
    exact propext ⟨fun h j => (class_eq ..).mp (h i j),fun h u v =>
      (class_eq ..).mpr ((h v).trans (h u).symm)⟩
  · exact fun C _ e => ind_false (fun h => e (h i).symm)
  exact fun h => (h (mem_image_of_mem _ (y i).property)).elim

theorem one_group (s : ℝ) (n : ℕ) (ω : Ω) (a : 0 < k) :
    (batch (Fin k) (Point 3 n)).prob (fun y => ∀ i j, Same (physical s n ω) (y i) (y j)) =
      ∑' i, share s n ω i ^ k := by
  rw [Law.prob]
  simp_rw [fun y => equal_classes s n ω y a]
  rw [Law.sum (batch (Fin k) (Point 3 n)) (loops s n ω) (fun C y => ind (∀ i, classAt s n ω (y i) = C)),
    tsum_eq_sum (f := fun i => share s n ω i ^ k) (s := range (loops s n ω).card) (fun i h => by
      rw [share_pad (le_of_not_gt (mt mem_range.mpr h)),zero_pow a.ne'])]
  change _ = ∑ i ∈ range (loops s n ω).card,
    ((entry (loops s n ω) i).card / V n)^k
  rw [rank_sum _ (fun C => ((C.card:ℝ) / V n)^k)]
  apply sum_congr rfl
  intro C hC
  change (batch (Fin k) (Point 3 n)).prob (fun y => ∀ i, classAt s n ω (y i) = C) = _
  rw [batch_product (fun _ : Fin k => fun z => classAt s n ω z = C),prod_const,card_univ,
    Fintype.card_fin,class_prob hC]

def mixed (d : I → ℕ) (y : ℕ → ℝ) := ∏ i, ∑' j, y j ^ d i

def together (d : I → ℕ) := Together (Sigma.fst : Draw d → I)

theorem grouped_mass (s : ℝ) (n : ℕ) (d : I → ℕ) (u : ∀ i, 0 < d i) :
    observed (spatialLaw s n) (together d) =
      ∫ ω, mixed d (share s n ω) ∂law 3 s := by
  rw [observed,Law.prob,sample,Law.pair_E,spatial_E]
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  have a := block_prob (physical s n ω) d
  simp only [Law.prob] at a
  dsimp only [together,mixed]
  rw [a]
  apply prod_congr rfl
  intro i _
  exact one_group s n ω (u i)

theorem mixed_limit :
    ∀ᶠ s : ℝ in atTop, ∀ (I : Type) [Fintype I] [DecidableEq I] (d : I → ℕ),
      (∀ i, 2 ≤ d i) →
      Tendsto (fun n => ∫ ω, mixed d (share s n ω) ∂law 3 s) atTop
        (𝓝 (theta 3 s ^ Fintype.card (Draw d) *
          ((orders (together d)).card / (Nat.factorial (Fintype.card (Draw d)):ℝ)))) := by
  filter_upwards [relation_limit] with s h
  intro I _ _ d v
  simp_rw [← fun n => grouped_mass s n d (fun i => by linarith [v i])]
  exact h (Draw d) _ (nontrivial v)

end Marks

end PD3
