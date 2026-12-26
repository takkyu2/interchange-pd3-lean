module

public import PD3.Extension
public import PD3.DepthPrice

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

variable {A : ℝ}

def trigger (B R j : ℕ) (O : Finset X) (x : X) :=
  ∃ U ∈ catalog C B R j x, U ⊆ O

def tax (B J R : ℕ) (O : Finset X) (x : X) (A : ℝ) :=
  1 + ∑ i ∈ range (J+1), A^(i+1)*ind (trigger C B R i O x)

theorem tax_one (a : 0 ≤ A) :
    1 ≤ tax C B J R O x A :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (pow_nonneg a _) (ind_mem _).1)

theorem tax_lead (a : 1 ≤ A) (l : i ≤ J) (t : trigger C B R i O x) :
    A^(i+1) ≤ tax C B J R O x A := by
  unfold tax
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  have y := single_le_sum (s := range (J+1))
    (f := fun k => A^(k+1)*ind (trigger C B R k O x))
    (fun k _ => mul_nonneg (pow_nonneg (zero_le_one.trans a) _) (ind_mem _).1)
    (mem_range.mpr (Nat.lt_succ_of_le l))
  simpa only [ind_true t,mul_one] using y

def clearAbove (B J R k : ℕ) (O : Finset X) :=
  ∀ i ≤ J, ∀ x, shadow C B R i x O → i ≤ k

theorem no_port (g : RangeOK B N J) (v : 0 < R) (l : j ≤ k)
    (t₀ : k ≤ J) (u₀ : clearAbove C B J R k O) (b : 4 * width B R j < N)
    (h : ¬ ∃ y, port C B J R (width B R j) O x y) :
    ∃ i, j ≤ i ∧ i ≤ k ∧ trigger C B R i O x := by
  have hp : 0 < B := by linarith [g.base]
  by_cases t : ∃ i, j ≤ i ∧ i ≤ k ∧ trigger C B R i O x
  · exact t
  have u := ray_start C (C.root x) (width B R j)
  rw [C.repr] at u
  refine ⟨j,le_rfl,l,saturated C g v (wide_ray C _ b) (l.trans t₀) le_rfl u
    ((G.self _).trans_le (Nat.zero_le _)) ?_⟩
  intro z _ d
  have q : blocked C B J R O z := by
    by_contra m
    have a : ¬Alarm.red C B J R O z := by
      rintro ⟨i,hi,r⟩
      exact m (blocked_of_atom C rfl hi r)
    obtain ⟨y,w,k⟩ := Alarm.green_site C g a
    exact h ⟨y,k,z,d,m,mem_ball.mp w⟩
  obtain ⟨i,hi,e⟩ := q
  rcases le_total i j with k|k
  · exact ⟨i,k,e⟩
  have a := width_mono hp R k
  exact (t ⟨i,k,u₀ i hi z e,shadow_catalog C g hi v (by omega : G.dist x z ≤ 2*width B R i) e⟩).elim

theorem pick_port (g : RangeOK B N J) (v : 0 < R) (l : j ≤ k)
    (t₀ : k ≤ J) (u₀ : clearAbove C B J R k O) (b : 4 * width B R j < N) (e : ∃ y, port C B J R (width B R j) O x y) :
    ∃ i ≤ j, (∃ y, port C B J R (width B R i) O x y) ∧
      ∀ A : ℝ, 1 ≤ A → A^i ≤ tax C B k R O x A := by
  have h : ∃ i, ∃ y, port C B J R (width B R i) O x y := ⟨j,e⟩
  have f := Nat.find_min' h e
  refine ⟨Nat.find h,f,Nat.find_spec h,fun A a => ?_⟩
  by_cases p : Nat.find h = 0
  · rw [p,pow_zero]
    exact tax_one C (zero_le_one.trans a)
  have hp : 0 < B := by linarith [g.base]
  have w := width_mono hp R (show Nat.find h - 1 ≤ j by omega)
  obtain ⟨i,k,m,u⟩ := no_port C g v (show Nat.find h-1 ≤ k by omega) t₀ u₀ (by omega)
    (Nat.find_min h (by omega : Nat.find h-1 < Nat.find h))
  exact (pow_le_pow_right₀ a (show Nat.find h ≤ i+1 by omega)).trans (tax_lead C a m u)


variable {Y : Type} [Fintype Y] (μ : Law Y) (O₀ : Y → Finset X) {p : ℝ}

theorem trigger_bound (b : 0 < B) (r : 0 < R) (l : i ≤ J)
    (w : priceFactor B * (R:ℝ)^3 * p^6 ≤ 1/2)
    (price : ∀ U, Sparse G B 2 U → U.card ≤ 6*2^J →
      μ.prob (fun o => U ⊆ O₀ o) ≤ p^U.card) (x : X) :
    μ.prob (fun o => trigger C B R i (O₀ o) x) ≤ (1/2:ℝ)^(2^i) := by
  rw [← one_mul ((1/2:ℝ)^(2^i))]
  refine one_depth (G := G) μ O₀ zero_le_one w (fun U s u => ?_) (catalog C B R i x)
    (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (catalog_count C b r i x)) ?_
  · rw [one_mul]
    exact price U s (u.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l)))
  intro U h
  exact ⟨(catalog_shape C h).1,(catalog_shape C h).2.1⟩

theorem tax_mean (b : 0 < B) (r : 0 < R) (a : 0 ≤ A)
    (w : priceFactor B * (R:ℝ)^3 * p^6 ≤ 1/2)
    (price : ∀ U, Sparse G B 2 U → U.card ≤ 6*2^J →
      μ.prob (fun o => U ⊆ O₀ o) ≤ p^U.card) (x : X) :
    (μ.E fun o => tax C B J R (O₀ o) x A) ≤
      1+∑ i ∈ range (J+1), A^(i+1)*(1/2:ℝ)^(2^i) := by
  simp only [tax,Law.add,Law.const,Law.sum,Law.const_mul]
  exact add_le_add le_rfl (sum_le_sum fun i h => mul_le_mul_of_nonneg_left
    (trigger_bound C μ O₀ b r (Nat.le_of_lt_succ (mem_range.mp h)) w price x) (pow_nonneg a _))


end Conduct
end Gap

end PD3
