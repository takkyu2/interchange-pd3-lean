module

public import PD3.PriceWaves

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

variable {k : ℕ} {a b c : ℝ}

theorem fee_unit (p : 0 < a) (q : a ≤ 2^h) (y : 0 ≤ b) (z : 0 ≤ c) :
    normFee B k h (1/a) b c ≤ normFee B k 0 1 b c / a := by
  have g : 0 ≤ compareCost B := by unfold compareCost capacityCost;positivity
  refine le_trans (b := 11000000000 * (2*(1+64^k)*(1/a) +
    2*(131^3*b+c)/a) * (16*compareCost B)) ?_ ?_
  · unfold normFee
    gcongr
  unfold normFee
  rw [pow_zero]
  exact le_of_eq (by ring)

theorem Long.fee (g : Long s) (hs : 0 < s) (B k : ℕ) (u : Scale w) :
    ∃ j Q, ∀ᶠ n in atTop, ∀ ρ, Region 1 Q n ρ → ∀ᶠ m in atTop,
      ∀ d : Fin 3, Conduct.bill B k (steps j n) n s ρ d m ≤ 1/w n*V n := by
  let C := normFee B k 0 1 (rareLimit (tariff B)) (16*clockMom s 4)
  have p : 1 ≤ |C|+1 := le_add_of_nonneg_left (abs_nonneg _)
  obtain ⟨j,Q,r⟩ := g (k+2) _ ((scale_const p).mul u)
  refine ⟨j,Q,?_⟩
  filter_upwards [u.2,r] with n b t
  have c : 0 < w n := by linarith
  have a : 0 < (|C|+1)*w n := by positivity
  intro ρ v
  apply eventually_all.mpr
  intro d
  refine (bill_limit hs B k (steps j n) n ρ d).eventually (ge_mem_nhds ?_)
  have h := fee_unit (B := B) (k := k) a t.1 (rareLimit_nn (tariff B))
    (by unfold clockMom;positivity : 0 ≤ 16*clockMom s 4)
  refine (fee_bound hs d _ (t.2 _ v d)).trans_lt
    (mul_lt_mul_of_pos_right (h.trans_lt ?_) (V_pos n))
  change C / _ < _
  rw [div_lt_div_iff₀ a c,one_mul]
  exact mul_lt_mul_of_pos_right (by linarith [le_abs_self C]) c

def Quiet (s : ℝ) :=
  ∀ A : Setup, 100000 ≤ A.B → 0 < A.p → A.p ≤ 1 → ∀ u : ℕ → ℝ, Scale u →
    ∃ q : ℕ, ∀ᶠ n in atTop, ∀ ρ, Region 1 q n ρ → ∀ᶠ m in atTop, ∀ i : Fin 3,
      (lot n s ρ A.p m).E (netSquare i) * network A.B A.r s A.p n ≤ 1/u n * V n

theorem quiet : ∀ᶠ s in atTop, Quiet s := by
  filter_upwards [net_payment,eventually_gt_atTop 0] with s g hs
  intro A B hp h₁ u v
  let w := network A.B A.r s A.p
  obtain ⟨q,y⟩ := g _ ((((slow_const 4).mul v.1)).mul (network_slow B A.r s A.p))
  refine ⟨q,?_⟩
  filter_upwards [y,v.2] with n z t₀
  have t : 0 < u n := by linarith
  intro ρ a
  apply eventually_all.mpr
  intro i
  refine ((net_convergence hs hp h₁ n ρ i).mul_const (w n)).eventually (ge_mem_nhds ?_)
  rw [net_axes hs,div_mul_eq_mul_div,lt_div_iff₀ t]
  have c : 0 ≤ netMean s ρ n 0 := Law.nonneg_E _ fun _ => integral_nonneg fun _ => sq_nonneg _
  have f := z ρ a.1 a.2.1
  change |4*u n * w n| * _ ≤ 3 at f
  rw [← mul_div_assoc,div_le_iff₀ (V_pos n)] at f
  linarith only [(mul_le_mul_of_nonneg_right (le_abs_self _) c).trans f,V_pos n]
end Price
end Gap.Sync

end PD3
