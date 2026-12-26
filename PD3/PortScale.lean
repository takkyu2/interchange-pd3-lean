module

public import PD3.PortRadius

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

def scale (B i : ℕ) := width B 16 i
def reach (B i : ℕ) := radius B (i+4) (scale B i) 16
def tariff (B : ℕ) := 2*(B:ℝ)^3
def capacityCost (B : ℕ) := 27*((B:ℝ)^6)^3

theorem tariff_one (b : 0 < B) : 1 ≤ tariff B :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by exact_mod_cast b))

theorem scale_fit (b : 100000 ≤ B) (i : ℕ) : 2*scale B i + 16 ≤ B^(i+4) := by
  have l : 0 < B^i := pow_pos (by omega) _
  have h : 2*(factor B*16)+16 ≤ B^4 := by
    unfold Canopy.factor
    have y : 100000^2*B ≤ B^3 := by
      rw [pow_succ B 2]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left b _)
    exact le_trans (by omega) (Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 3 ≤ 4))
  unfold scale width
  rw [add_comm i,pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [add_mul,← mul_assoc 2]
  omega

theorem reach_fit (b : 100000 ≤ B) (i : ℕ) : reach B i ≤ B^(i+6) := by
  have e := scale_fit b i
  have t : 1+30000*B ≤ B^2 := by
    have := Nat.mul_le_mul_right B b
    rw [pow_two]
    omega
  rw [show i+6 = 2+(i+4) by omega,pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_right _ t)
  unfold reach radius
  rw [add_mul,one_mul]
  omega

theorem reach_room (g : RangeOK B N J) (k : j+6 ≤ J) :
    4 * width B 16 j < N ∧ 4*(reach B j+2) < N := by
  have z := g.atScale k
  have x := reach_fit g.base j
  have p : 0 < B^(j+6) := pow_pos (by linarith [g.base]) _
  unfold reach radius scale at *
  constructor <;> omega

theorem size_le (b : 100000 ≤ B) (i : ℕ) :
    (tariff B ^ i)⁻¹ * size (reach B i) ≤ capacityCost B * (1/2:ℝ)^i := by
  have bp : 0 < B := by omega
  have p : 0 < B^(i+6) := pow_pos bp _
  have k := reach_fit b i
  have l : ((2*reach B i+1 : ℕ) : ℝ) ≤ 3*(B:ℝ)^(i+6) := by
    exact_mod_cast (by omega : 2*reach B i+1 ≤ 3*B^(i+6))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) l 3)
      (by unfold tariff; positivity : 0 ≤ (tariff B^i)⁻¹)).trans_eq ?_
  unfold tariff capacityCost
  rw [mul_pow,pow_add,mul_pow,mul_pow,← pow_mul (B:ℝ) 3 i,mul_comm 3 i,pow_mul (B:ℝ) i 3,one_div,inv_pow]
  have hb : 0 < (B:ℝ) := by positivity
  field_simp
  ring

end Conduct
end Gap

end PD3
