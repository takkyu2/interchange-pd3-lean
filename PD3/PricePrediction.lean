module

public import PD3.PriceScale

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

variable {r : ℕ → ℕ}

theorem Slow.cut (v : Slow r) (w : Tendsto r atTop atTop) :
    Slow (fun n => markCut (r n)) := by
  refine (Below.pow v 250).mono ?_
  filter_upwards [w.eventually (eventually_ge_atTop 1000)] with n b
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact cut_250 (by exact_mod_cast b)

def Precise (s : ℝ) :=
  ∀ (p : ℝ), 0 < p → p ≤ 1 → ∀ w : ℕ → ℝ, Scale w →
    ∃ (Q : ℕ) (r : ℕ → ℕ), Slow r ∧ ∀ᶠ n in atTop, ∀ ρ, Region 1 Q n ρ →
      ∀ᶠ m in atTop, (rooted (lot n s ρ p m)).prob (fun x => ¬Predict (r n) x) ≤ 1/w n

theorem precise : ∀ᶠ s in atTop, Precise s := by
  filter_upwards [small_residual,eventually_gt_atTop 0] with s y hs
  obtain ⟨k,u⟩ := y
  intro p hp z w v
  have j := (scale_const (by norm_num : (1:ℝ) ≤ 2)).mul v
  obtain ⟨r,a,c,b⟩ := j.choose
  have l := a.cut c
  obtain ⟨Q,room⟩ := (Below.pow a 400 : Polylog (fun n => (r n:ℝ)^400))
  refine ⟨max Q k,_,l,?_⟩
  filter_upwards [c.eventually u,b,c.eventually (eventually_ge_atTop 1000),v.2,room,
    (Below.pow a 401).lt_side,(j.1.mul l).lt_side] with n g h h₀ d f e t
  intro ρ y
  have m : 1 ≤ logSide n := by linarith only [f.1]
  obtain ⟨U,cut,err⟩ := g n ((le_abs_self _).trans e.le) ρ y.1.1.le
    (weaker y m (le_max_right ..)).2.1
    ((le_abs_self _).trans (f.2.trans (weaker y m (le_max_left ..)).2.1))
  refine predict_eventual hs hp z ⟨y.1.1.le,y.1.2⟩ cut ?_
  have b₀ : 1 ≤ (r n:ℝ) := by exact_mod_cast (show 1 ≤ r n by omega)
  have h₁ : (r n:ℝ)^(-69:ℤ) ≤ 1/(2*w n) := by
    change (r n:ℝ)^(-(69:ℕ):ℤ) ≤ _
    rw [zpow_neg,zpow_natCast,← one_div]
    exact one_div_le_one_div_of_le (by linarith) (h.trans (le_self_pow₀ b₀ (by decide)))
  have h₂ : ρ * markCut (r n) < 1/(2*w n) := by
    rw [lt_div_iff₀ (by linarith : 0 < 2*w n),mul_assoc,mul_comm _ (2*w n)]
    have y₂ := y.2.2
    rw [pow_one] at y₂
    exact (mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt t) y.1.1).trans_le y₂
  exact (add_lt_add_of_le_of_lt (err.trans h₁) h₂).trans_eq (by ring)

end Price
end Gap.Sync

end PD3
