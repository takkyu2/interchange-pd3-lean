module

public import PD3.PriceQuiet

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)

open CurrentBand Canopy Wind Marks
namespace Price
variable {q e h i : ℕ} {β ε δ : ℝ} {w : ℕ → ℝ}
set_option synthInstance.maxSize 1024

variable {Y : Type} [Fintype Y] {X : Type} [DecidableEq X] [Fintype X]
  {G : Ground X} {N j J : ℕ} (C : Chart 3 N G) (μ : Law Y) (O : Y → Finset X)

theorem strong_trigger (b : 0 < B) (l : i ≤ J)
    (w : priceFactor B * (16:ℝ)^3 * (2*p)^6 ≤ 1/2)
    (v : ∀ U, Sparse G B 2 U → U.card ≤ 6*2^J →
      μ.prob (fun o => U ⊆ O o) ≤ p^U.card) (x : X) :
    μ.prob (fun o => trigger C B 16 i (O o) x) ≤ ((1/2:ℝ)^7)^(2^i) := by
  have f : priceFactor B * ((16:ℕ):ℝ)^3 * (2*p)^6 ≤ 1/2 := by simpa using w
  rw [← pow_mul,show 7*2^i = 6*2^i + 2^i by omega,pow_add]
  refine one_depth (G := G) μ O (by positivity) f (fun U s u => ?_) (catalog C B 16 i x)
    (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (catalog_count C b (by decide) i x)) ?_
  · refine (v U s (u.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l)))).trans_eq ?_
    rw [← u,← mul_pow]
    congr 1
    ring
  intro U h
  exact ⟨(catalog_shape C h).1,(catalog_shape C h).2.1⟩

theorem stronger_factor {d t : ℝ} (u : 1 ≤ s) (a : Costs B j t s d) :
    priceFactor B * (16:ℝ)^3 * (2*(1/t)^90)^6 ≤ 1/2 := by
  have y : (256:ℝ) ≤ (B^j:ℕ) := by linarith [a.2.2.2.1]
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) y 3) (Nat.cast_nonneg (α := ℝ) (priceFactor B)))
    (by positivity : 0 ≤ ((1/t)^90)^6)
  rw [mul_pow (2:ℝ) _ 6]
  linarith only [z.trans a.2.2.2.2.1]

theorem plus_four (a b : ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
  have h : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (a^2-b^2)]

theorem range_four (f : ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ range j, f i)^4 ≤ ∑ i ∈ range j, (8:ℝ)^(i+1)*(f i)^4 := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ',sum_range_succ']
    refine (plus_four ..).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (ih fun i => f (i+1)) le_rfl) (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_)
    rw [mul_add,mul_sum]
    simp only [pow_succ' (8:ℝ) (_+1),mul_assoc,zero_add,pow_one]

theorem four_ind (z : Prop) : ind z ^ 4 = ind z := by
  by_cases h : z <;> simp [ind,h]

theorem tax_four (A : ℝ) (O : Finset X) (x : X) (B J R : ℕ) :
    tax C B J R O x A ^ 4 ≤ 8 * tax C B J R O x (8*A^4) := by
  unfold Conduct.tax
  apply (plus_four _ _).trans
  rw [one_pow]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((range_four ..).trans_eq ?_)) (by norm_num)
  apply sum_congr rfl
  intro i _
  rw [mul_pow _ _ 4,four_ind,← mul_assoc,mul_pow (8:ℝ),← pow_mul,← pow_mul A,mul_comm _ 4]

def premium (a : ℝ) := 8*((2*a)^2)^4

theorem rare_unit (a : ℝ) (i : ℕ) :
    (8:ℝ)^(i+1) * (rareAt a i ^ 4 * ((1/2:ℝ)^7)^(2^i)) ≤
      premium a ^ (i+1) * (1/2:ℝ)^(2^i) := by
  have e : (((2:ℝ)^(2^i/2:ℕ))^4)*((1/2:ℝ)^7)^(2^i) ≤ (1/2:ℝ)^(2^i) := by
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀
        (by norm_num : (1:ℝ) ≤ 2) (Nat.div_le_self ((2:ℕ)^i) 2)) 4) (by positivity)).trans ?_
    rw [← pow_mul,mul_comm _ 4,pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  unfold rareAt premium
  rw [mul_pow _ _ 4,mul_assoc _ _ (((1/2:ℝ)^7)^(2^i)),mul_pow (8:ℝ) _ (i+1),mul_assoc]
  rw [show (((2*a)^(i+1))^2)^4 = (((2*a)^2)^4)^(i+1) by
    simp only [← pow_mul];congr 1;ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (by positivity)) (by positivity)

end Price
end Gap.Sync

end PD3
