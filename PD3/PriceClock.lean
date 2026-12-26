module

public import PD3.PriceValue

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

theorem clock_a (s β : ℝ) (A : Setup) (k : ℕ) :
    Valued s A β (fun n m _ _ o => sumW (table n s m) o.2.1 k) := by
  apply fixed_cost (c := clockCost s A.p (k*4))
  intro n m l ρ _ w α
  obtain ⟨_,_,_,_,_,_,_,_,hp,_,hq,_⟩ := w.1
  refine volume_charge (fun v => weight (table n s m) v.1.2.1 v.2 ^ k)
    (fun v => pow_nonneg (zero_le_one.trans (one_weight ..)) k) (fun _ _ => le_rfl) ?_
  have j := moment_sum (ρ*V n) hq hp w.2.1 w.2.2.1 (k*4)
  rw [vol_eq] at j
  simp only [← pow_mul]
  exact j

theorem clock_b (s β : ℝ) (A : Setup) (k : ℕ) :
    Valued s A β (fun n m _ _ o => sumW (table n s m) o.2.2 k) := by
  apply fixed_cost (c := clockCost s A.p (k*4))
  intro n m l ρ _ w α
  obtain ⟨_,_,_,_,_,_,_,_,hp,_,hq,_⟩ := w.1
  refine volume_charge (fun v => weight (table n s m) v.1.2.2 v.2 ^ k)
    (fun v => pow_nonneg (zero_le_one.trans (one_weight ..)) k) (fun _ _ => le_rfl) ?_
  have j := act_moment (ρ*V n) hq hp w.2.1 w.2.2.1 (k*4)
  rw [vol_eq] at j
  simp only [← pow_mul]
  exact j

theorem tax_price (s β : ℝ) (A : Setup) {D : ℝ} (z : 0 ≤ D) :
    Valued s A β (fun n _ l _ o => totalTax (world n) A.B (testLevel n) (A.B^A.r)
      (fog A.r A.B A.p l o) D) := by
  apply fixed_cost (c := 8*allowance (8*D^4))
  intro n m l ρ _ u α
  let H (o : draw n s m) (y : Point 3 n) (a : ℝ) :=
    Conduct.tax (world n) A.B (testLevel n) (A.B^A.r) (fog A.r A.B A.p l o) y a
  refine volume_charge (fun v => H v.1 v.2 D)
    (fun _ => zero_le_one.trans (tax_one _ z)) (fun _ _ => le_rfl) ?_
  have x := u.2.2.2.2.1 (8*D^4) (by positivity)
  refine (Law.mono _ (g := fun o => 8 * totalTax (world n) A.B (testLevel n) (A.B^A.r)
    (fog A.r A.B A.p l o) (8*D^4)) ?_).trans ?_
  · intro o
    rw [totalTax,mul_sum]
    exact sum_le_sum fun i _ => tax_four ..
  rw [Law.const_mul,mul_left_comm (V n)]
  exact mul_le_mul_of_nonneg_left x (by norm_num)

theorem toll_price (s β : ℝ) (A : Setup) :
    Valued s A β (fun n m l _ o => tollCost (world n) A.B (testLevel n) A.r
      (fog A.r A.B A.p l o) (table n s m) o.2.1 o.2.2) := by
  have y := tax_price s β A (show 0 ≤ tariff A.B ^ 8 by positivity)
  have z : 0 ≤ capacityCost A.B := by unfold capacityCost;positivity
  exact (((clock_b s β A 8).add
    (y.left (show 0 ≤ (tariff A.B ^ (1+A.r))^8 by positivity))).left z).add
    ((clock_a s β A 2).left (show 0 ≤ 2*capacityCost A.B by positivity))

def bright (A : Setup) (l : List (Indices 3 n s m)) (o : draw n s m) (x : Point 3 n) :=
  rare (world n) A.B (testLevel n) 16 (Conduct.obstacles A.p l o) x (tariff A.B)

theorem peak_price (s β : ℝ) (A : Setup) :
    Valued s A β (fun _ _ l _ o => ∑ x, bright A l o x ^ 2) := by
  apply fixed_cost (c := allowance (premium (tariff A.B)))
  intro n m l ρ e _ α
  refine volume_charge (fun v => bright A l v.1 v.2 ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => le_rfl) ?_
  rw [Law.sum,← vol_eq]
  exact (sum_le_sum (s := univ) (fun i _ => e i)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_univ,vol])

theorem flow_four (s β : ℝ) (A : Setup) :
    Valued s A β (fun _ _ _ α o => ∑ x, sceneFlow α o x ^ 4) := by
  refine ((clock_a s β A 4).left (show 0 ≤ (2:ℝ)^4 by positivity)).change ?_
  intro n m l v i o z
  rw [sumW,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h := Panel.liveFlow_bound v i (o,x)
  simp only [Panel.liveFlow,ite_eq_left z] at h
  rw [← mul_pow,← Even.pow_abs (by decide : Even 4)]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem high_price (s β : ℝ) (A : Setup) :
    Valued s A β (fun _ _ l i o => Tent.highCost (sceneFlow i o) (bright A l o)) :=
  ((peak_price s β A).left (by norm_num : 0 ≤ (131:ℝ)^3)).add (flow_four s β A)

end Price
end Gap.Sync

end PD3
