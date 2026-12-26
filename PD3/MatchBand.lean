module

public import PD3.MatchSmooth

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
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

open Tent
variable {h : ℕ}

theorem double_band (b : spanAt h < side n) (f : Point 3 n → ℝ) :
    (2:ℝ)^(2*h) * ∑ x, (double h f x)^2 ≤ Tent.band (tor n) f (2^h) := by
  let g := Tent.convolve (tor n) f (2^h)
  have p : 0 < (2:ℕ)^h := by positivity
  let μ := tentLaw p
  have y : (∑ x, (double h f x)^2) ≤ ∑ x, (g x)^2 := by
    refine le_trans (b := ∑ x, μ.E fun i => g (atPos i.val x) ^ 2)
      (sum_le_sum fun x _ => ?_) ?_
    · unfold double
      rw [← tent_eval p x b]
      exact exp_square _ _
    rw [← Law.sum]
    refine le_of_eq (Eq.trans ?_ (μ.const _))
    exact μ.congr fun i => at_sum i.val (fun x => g x^2)
  refine (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (2:ℝ)^(2*h))).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [show (∑ y, f y * Tent.weight (tor n) (2^h) x y) =
      (↑(2^h:ℕ):ℝ) * g x by
    simpa only [mul_comm (f _) _,g] using Tent.weight_sum (G := tor n) f (2^h) x]
  push_cast
  rw [mul_pow,Nat.mul_comm,pow_mul]

open Canopy Wind

theorem compare_one (b : 0 < B) : 1 ≤ compareCost B := by
  have bp : (1:ℝ) ≤ B := by exact_mod_cast b
  have p : 1 ≤ pathFactor B := by
    unfold pathFactor
    push_cast
    linarith
  unfold compareCost capacityCost
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ p)) (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (one_le_pow₀ bp)))

theorem price_band (b : 0 < B) (e : h ≤ lastLevel n) (k : ℕ)
    (O : Finset (Point 3 n)) (f : Point 3 n → ℝ) :
    Tent.band (tor n) f (2^h) ≤ testPrice (world n) B (testLevel n) k h (lastLevel n) O f := by
  have g : Tent.band (tor n) f (2^h) ≤ ∑ i ∈ Ico h (lastLevel n+1),
      (i+1:ℝ)^(k+2) * Tent.band (tor n) f (2^i) := by
    refine le_trans (b := (h+1:ℝ)^(k+2) * Tent.band (tor n) f (2^h)) ?_
      (single_le_sum (f := fun i : ℕ => (i+1:ℝ)^(k+2) * Tent.band (tor n) f (2^i))
        (fun _ _ => mul_nonneg (by positivity) (Tent.band_nonneg ..))
        (mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_of_le e⟩))
    exact le_mul_of_one_le_left (Tent.band_nonneg ..) (one_le_pow₀ (by simp))
  unfold testPrice Tent.tailPrice
  have u := Tent.band_nonneg f (tor n) (2^h)
  have d := Tent.high_nonneg f (fun x => rare (world n) B (testLevel n) 16 O x (tariff B))
  refine le_trans ?_ (le_mul_of_one_le_right ?_
    (one_le_mul_of_one_le_of_one_le (by norm_num) (compare_one b)))
  · refine le_trans ?_ (le_mul_of_one_le_left ?_ (by norm_num))
    · exact g.trans ((le_mul_of_one_le_left (u.trans g)
        (by linarith [show 0 ≤ (64:ℝ)^k by positivity])).trans
        (le_add_of_nonneg_right (by positivity)))
    · have := u.trans g
      positivity
  have := u.trans g
  positivity

end Panel
end Gap.Sync

end PD3
