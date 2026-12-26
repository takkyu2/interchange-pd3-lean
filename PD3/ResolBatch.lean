module

public import PD3.ResolDrift
public import PD3.ConcreteCost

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


open Current.Resol

variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  {t k : ℕ} {β M : ℝ} {x y : I × X}

variable {ι : Type} [Fintype ι] {U : ι → I × X → ℝ} {Z : ι → X → ℝ} {f : I → ℝ}
    {A E : ℝ} {z : I × X} {Y : Finset (I × X)}

section
variable (D s U Z)
def batchWork := ∑ i, D.bareWork (U i)
def batchRow (z : I × X) := ∑ i, Z i (D.C.edge z.1).x * U i z
def batchGrid (x : X) := ∑ i, Z i x * D.potentialAt (U i) (s x)
def batchOff (z : I × X) := batchRow D U Z z - batchGrid D s U Z (D.C.edge z.1).x
def batchFee (G : Ground X) (B j R r : ℕ) (l : List I) (A : ℝ) (x : X) :=
  A * (2 * (∑ i, D.expense G B j R r l (U i) x) +
    2 * ∑ i, Grid.charge G ∅ (D.potentialAt (U i) ∘ s) x 1) +
    2 * district G B j R r (batchGrid D s U Z) x
end

theorem fee_pos (D : Probe I X) (s : X → X) (U : ι → I × X → ℝ) (Z : ι → X → ℝ)
    (G : Ground X) (B j R r : ℕ) (l : List I) (n : 0 ≤ A) (x : X) :
    0 ≤ batchFee D s U Z G B j R r l A x :=
  add_nonneg (mul_nonneg n (add_nonneg
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => D.expense_nonneg ..))
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Grid.charge_nonneg ..))))
    (mul_nonneg (by norm_num) (district_nn ..))

def batchPrice (B j R r : ℕ) (K low A E : ℝ) :=
  A * (2 * siteCost B j R r K low + 54 * spatialLoss B j R r K low) +
    2 * localLoss B j (2*r) R * E

variable (n : 0 ≤ A) (g : ∀ x, ∑ i, Z i x ^ 2 ≤ A)
  (w : ∀ i z, z ∈ D.cut → U i z = 0) (idle : ∀ i, D.Idle h (U i))

include a v n idle in
theorem fee_total (m : G.energy ∅ (batchGrid D s U Z) ≤ E * batchWork D U) :
    ∑ x, batchFee D s U Z G B j R r l A x ≤
      batchPrice B j R r K low A E * batchWork D U := by
  have g₀ := (district_total C B j R r _).trans (mul_le_mul_of_nonneg_left m
    (localLoss_nonneg ..))
  have p : (∑ x, ∑ i, D.expense G B j R r l (U i) x) ≤
      siteCost B j R r K low * batchWork D U := by
    rw [sum_comm,batchWork,mul_sum]
    exact sum_le_sum fun i _ => expense_bound _ v C B j R r (idle i)
  have q : (∑ x, ∑ i, Grid.charge G ∅ (D.potentialAt (U i) ∘ s) x 1) ≤
      27 * spatialLoss B j R r K low * batchWork D U := by
    rw [sum_comm,batchWork,mul_sum]
    apply sum_le_sum
    intro i _
    have o := Tent.local_total C (D.potentialAt (U i) ∘ s) 1
    norm_num at o
    rw [mul_assoc]
    exact o.trans (mul_le_mul_of_nonneg_left (a.grid (U i) v (idle i)) (by norm_num))
  unfold batchFee batchPrice
  simp only [sum_add_distrib,← mul_sum]
  linarith only [g₀,mul_le_mul_of_nonneg_left (add_le_add p q) n]

include a v n g in
theorem batch_outside (touch : (D.C.edge z.1).Touch z.2) (e : z ∉ D.unmarked)
    (m : ∃ n, 2*r < G.dist z.2 (D.truePerm^[n] z).2) :
    batchOff D s U Z z ^ 2 ≤ batchFee D s U Z G B j R r l A z.2 := by
  unfold batchOff batchRow batchGrid batchFee
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (by norm_num) (district_nn ..)))
  rw [mul_sum (a := (2:ℝ)), mul_sum (a := (2:ℝ)), ← sum_add_distrib]
  apply (sum_mul_sq_le_sq_mul_sq ..).trans
  refine mul_le_mul (g _) (sum_le_sum fun i _ => ?_)
    (sum_nonneg fun _ _ => sq_nonneg _) n
  have k := step_square (D.potentialAt (U i) ∘ s) (v.edges z.1) touch
  simp only [comp_apply] at k
  have b := a.leaving v (U i) e m
  linarith only [b,k,sq_nonneg (U i z - 2*D.potentialAt (U i) (s z.2) +
      D.potentialAt (U i) (s (D.C.edge z.1).x))]

include n g w in
theorem batch_inside (C : Chart 3 N G) (B j R : ℕ) (c : Closed D.truePerm Y) {y : I × X}
    (close : ∀ w ∈ Y, G.dist y.2 w.2 ≤ 2*r) (b : z ∈ Y) (e : z ∉ D.unmarked) :
    batchRow D U Z z ^ 2 ≤ A * ∑ i, D.expense G B j R r l (U i) z.2 := by
  apply (sum_mul_sq_le_sq_mul_sq ..).trans
  exact mul_le_mul (g _) (sum_le_sum fun i _ =>
    inside_zero (U i) C c close (w i) b e) (sum_nonneg fun _ _ => sq_nonneg _) n


include a v n g w in
theorem batch_center (b : D.Sectioned G N f) (c : Cycle D.truePerm Y) (l₀ : ∀ z ∈ Y, z ∉ D.unmarked) :
    ∃ p : ℝ, (∑ z ∈ Y, stepCharge D f z) * p = 0 ∧
      ∀ z ∈ Y, z ∈ D.slit h univ →
        (batchOff D s U Z z + p)^2 ≤ batchFee D s U Z G B j R r l A z.2 := by
  by_cases d : ∃ y ∈ Y, ∀ z ∈ Y, G.dist y.2 z.2 ≤ 2*r
  · obtain ⟨y,_,m⟩ := d
    refine ⟨batchGrid D s U Z y.2, mul_eq_zero_of_left (a.zero_local v b c.1 y m) _, ?_⟩
    intro z hz tz
    have x := ((D.in_slit ..).mp tz).2.1
    have d₁ : G.dist z.2 (D.C.edge z.1).x ≤ 2*(2*r) := by
      have := a.inner
      have := a.outer
      have := G.step z.2 _ (v.edges z.1)
      rcases x with w|w <;> rw [w] at this ⊢ <;> simp only [G.self] at * <;> omega
    have d₂ : G.dist z.2 y.2 ≤ 2*(2*r) := (C.symm ..).trans_le ((m z hz).trans (by omega))
    have u := batch_inside (l := l) n g w C B j R c.1 m hz (l₀ z hz)
    have w := a.district_sq (batchGrid D s U Z) d₁ d₂
    have q := mul_nonneg n (sum_nonneg (s := univ) fun i _ =>
      Grid.charge_nonneg G ∅ (D.potentialAt (U i) ∘ s) z.2 1)
    unfold batchFee batchOff
    linarith only [u,w,q,sq_nonneg (batchRow D U Z z +
      (batchGrid D s U Z (D.C.edge z.1).x - batchGrid D s U Z y.2))]
  refine ⟨0,mul_zero _,?_⟩
  intro z hz tz
  have e : ∃ n, 2*r < G.dist z.2 (D.truePerm^[n] z).2 := by
    by_contra! e
    refine d ⟨z,hz,fun w hw => ?_⟩
    obtain ⟨n,rfl⟩ := escaped c hz hw
    exact e n
  rw [add_zero]
  exact a.batch_outside v n g ((D.in_slit ..).mp tz).2.1 (l₀ z hz) e


end Layout
end Probe
end Gap

end PD3
