module

public import PD3.PriceClock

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

def wavesCost (A : Setup) (h : ℕ) (α : Fin 3) (o : draw n s m) :=
  ∑ i ∈ Ico h (lastLevel n+1), (i+1:ℝ)^(A.k+2) * Tent.band (tor n) (sceneFlow α o) (2^i)

def tariffCost (A : Setup) (h : ℕ) (l : List (Indices 3 n s m)) (α : Fin 3) :=
  scenePrice A.B A.k h α (Conduct.obstacles A.p l)

def full (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3) :=
  payoff A.B A.r A.k A.p (ceilingW n) l α

theorem waves_nn (A : Setup) (h : ℕ) (α : Fin 3) (o : draw n s m) :
    0 ≤ wavesCost A h α o := sum_nonneg fun _ _ => mul_nonneg (by positivity) (Tent.band_nonneg ..)

theorem waves_price (u : Ready A l) (h : ℕ) (α : Fin 3) (o : draw n s m) :
    wavesCost A h α o ≤ tariffCost A h l α o := by
  have b : 0 < A.B := by linarith [u.1.base]
  have v := waves_nn A h α o
  have z := Tent.high_nonneg (sceneFlow α o) (bright A l o)
  change _ ≤ 11000000000 * (2*(1+64^A.k)*wavesCost A h α o +
    2*Tent.highCost (sceneFlow α o) (bright A l o)/(2:ℝ)^h) * (16*compareCost A.B)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (Panel.compare_one b)))
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact (le_mul_of_one_le_left v
    (by linarith [show 0 ≤ (64:ℝ)^A.k by positivity])).trans (le_add_of_nonneg_right (by positivity))

theorem price_le (u : Ready A l) (α : Fin 3) (o : draw n s m) :
    tariffCost A 0 l α o ≤ full A l α o := by
  obtain ⟨_,_,_,_,_,_,_,hs,hp,b,_⟩ := u
  have v : 0 ≤ tariffCost A 0 l α o := test_price_nn ..
  have y : 1 ≤ 8 * Probe.wireLoss (32*s/A.p) A.p := by
    have j : 1 ≤ 1/A.p := (le_div_iff₀ hp).mpr (by linarith)
    unfold Probe.wireLoss
    linarith [show 0 ≤ (2+32*s/A.p)/A.p by positivity]
  have x := tollCost_nn (world n) A.B (testLevel n) A.r (fog A.r A.B A.p l o)
    (table n s m) o.2.1 o.2.2
  have t := meterCost_nn A.B (by positivity : 0 ≤ 32*s/A.p) hp
  have j := netCost_nn A.B (testLevel n) A.r (fineLevel n) (by positivity : 0 ≤ 32*s/A.p)
    (by unfold ceilingW;positivity : 0 ≤ ceilingW n) hp
  have e : 0 ≤ sumW (table n s m) o.2.1 2 := by unfold sumW;positivity
  rw [full,payoff,effort]
  refine (le_mul_of_one_le_right v y).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine le_trans ?_ (le_mul_of_one_le_left ?_ (by norm_num))
  · exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  unfold tariffCost scenePrice at v
  positivity

theorem wave_split (h : ℕ) (g : Pool.usable A l o) (α : Fin 3) :
    wavesCost A 0 α o =
      V n * spatial (block A l α h) o + wavesCost A h α o := by
  rw [block_eval g, mul_div_cancel₀ _ (V_pos n).ne']
  have a : {i ∈ Ico 0 (lastLevel n+1) | i < h} =
      Ico 0 (min h (lastLevel n+1)) := by ext i; simp only [mem_filter,mem_Ico]; omega
  have b : {i ∈ Ico 0 (lastLevel n+1) | ¬i < h} =
      Ico h (lastLevel n+1) := by ext i; simp only [mem_filter,mem_Ico]; omega
  rw [← a]
  unfold wavesCost
  rw [← b,sum_filter_add_sum_filter_not]

theorem block_mean (v : Funded A β ρ l) (h : ℕ) (α : Fin 3) :
    (lot n s ρ A.p m).E (spatial (block A l α h)) ≤ β := by
  have u := v.1
  rw [← mul_le_mul_iff_right₀ (V_pos n),← Law.const_mul]
  refine le_trans (Law.mono _ ?_) (v.2.2.2.2.2.2.2.1 α)
  intro o
  have a := (waves_price u 0 α o).trans (price_le u α o)
  by_cases y : Pool.usable A l o
  · rw [wave_split h y] at a
    exact (le_add_of_nonneg_right (waves_nn A h α o)).trans a
  rw [block_zero y,mul_zero]
  exact (waves_nn A 0 α o).trans a

theorem late_mean (v : Funded A β ρ l) (h : ℕ) (α : Fin 3) :
    (lot n s ρ A.p m).E (wavesCost A h α) ≤ Conduct.bill A.B A.k h n s ρ α m :=
  (Law.mono _ (waves_price v.1 h α)).trans (v.2.2.2.2.2.2.1 h α)

end Price
end Gap.Sync

end PD3
