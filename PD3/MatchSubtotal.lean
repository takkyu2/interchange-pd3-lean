module

public import PD3.MatchSelect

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

def subtotal (P : Panel Ω s m) (α : Fin 3) (B M : ℕ) (z : Vec) (ω : Ω) :=
  ∑ j : Label B s m, ind (Close M z (mark j).origin) * P.impact α j ω

theorem impact_nn (P : Panel Ω s m) (α : Fin 3) (j : Label B s m) (ω : Ω) :
    0 ≤ P.impact α j ω := Law.nonneg_E _ fun _ => abs_nonneg _

theorem subtotal_nn (P : Panel Ω s m) (α : Fin 3) (B M : ℕ) (z : Vec) (ω : Ω) :
    0 ≤ P.subtotal α B M z ω :=
  sum_nonneg fun _ _ => mul_nonneg (ind_mem _).1 (impact_nn ..)

theorem volume_cube (z : Vec) (M : ℕ) : ((cube z M).card:ℝ) = volume M := by
  rw [cube_card,volume_eq]
  push_cast
  rfl

theorem subtotal_cover (P : Panel Ω s m) (α : Fin 3) (B M : ℕ) (ω : Ω) :
    (∑ z ∈ cube (0 : Vec) (B/2), P.subtotal α B M z ω) ≤
      volume M * P.effect α B ω := by
  unfold subtotal effect
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (impact_nn ..)
  have d : (cube (0 : Vec) (B/2)).filter (fun z => Close M z (mark j).origin) ⊆
      cube (mark j).origin M := fun z h => in_cube.mpr (mem_filter.mp h).2.symm
  rw [← volume_cube (mark j).origin]
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card d))
  rw [← mul_one ((Finset.card _):ℝ),← nsmul_eq_mul,← sum_const,sum_filter]
  exact sum_le_sum fun z _ => by by_cases h : Close M z (mark j).origin <;> simp [h]

theorem half_volume (B : ℕ) : volume B ≤ 27 * volume (B/2) := by
  have t : 2*(B:ℝ)+1 ≤ 3*(2*((B/2:ℕ):ℝ)+1) := by
    exact_mod_cast (by omega : 2*B+1 ≤ 3*(2*(B/2)+1))
  rw [volume_eq,volume_eq]
  exact (pow_le_pow_left₀ (by positivity) t 3).trans_eq (by ring)

theorem low_subtotal (P : Panel Ω s m) (α : Fin 3) (B M : ℕ)
    {d : ℝ} (p : 0 ≤ d) (h : P.prob.E (P.effect α B) ≤ volume B * d) :
    ∃ z, Close (B/2) 0 z ∧ P.prob.E (P.subtotal α B M z) ≤ 27 * volume M * d := by
  have t := P.prob.mono (P.subtotal_cover α B M)
  rw [Law.sum,Law.const_mul] at t
  by_contra! g
  have r := sum_lt_sum_of_nonempty
    (show (cube (0 : Vec) (B/2)).Nonempty from ⟨0,in_cube.mpr (Close.refl _ _)⟩)
    (fun z w => g z (in_cube.mp w))
  rw [sum_const,nsmul_eq_mul,volume_cube] at r
  exact (not_le.mpr r) (t.trans ((mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right (half_volume B) p)) (volume_pos M).le).trans_eq (by ring)))

end Panel
end Gap.Sync

end PD3
