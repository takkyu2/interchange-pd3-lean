module

public import PD3.Tick

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks Marks Gap Gap.Wind VectorOrder
variable {s η K : ℝ} {n r k m j : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {y : I → Point 3 n}

open Toth34.Route Current Splice
variable {X : Type} [Fintype X] [DecidableEq X] {π : Equiv.Perm X} {x : I → X}
  {i : I} {t u : ℕ}

variable {z w : X} {M G l : ℕ}

open PD3.Dyadic TraceArc Real
variable {v : Point 3 n} {d : Fin 3} {H : ℕ}

def leg (s : ℝ) (n : ℕ) (ω : Ω) (v : Point 3 n) (t : ℕ) (d : Fin 3) :=
  (PD3.S s n ω v.val t d:ℝ) / √(V n)

def bound (s : ℝ) (n H : ℕ) (ω : Ω) (d : Fin 3) := shortMax s n H d ω / √(V n)

theorem bound_nn (s : ℝ) (n H : ℕ) (ω : Ω) (d : Fin 3) : 0 ≤ bound s n H ω d := by
  obtain ⟨x,h,t,b,e⟩ := short_eq s n H d ω
  exact div_nonneg ((abs_nonneg _).trans_eq e.symm) (sqrt_nonneg _)

theorem leg_paid (s : ℝ) (n : ℕ) (ω : Ω) (v : Point 3 n) (t : ℕ) (d : Fin 3) :
    leg s n ω v t d =
      paid (physical s n ω) (flow (physical s n ω) (axisTrue s n ω d)) v t := by
  unfold leg PD3.S paid
  rw [Finset.sum_apply d,Int.cast_sum,Finset.sum_div]
  exact sum_congr rfl fun j _ => by rw [Marks.flow,axisTrue,iterate_physical]

theorem leg_add (s : ℝ) (n : ℕ) (ω : Ω) (v : Point 3 n) (t u : ℕ) (d : Fin 3) :
    leg s n ω v (t+u) d = leg s n ω v t d +
      leg s n ω ((physical s n ω)^[t] v) u d := by
  simp only [leg_paid,paid_append]

theorem leg_budget (t : ℕ) (d : Fin 3) (p : t ≤ H)
    (l : t ≤ (classAt s n ω v).card) : |leg s n ω v t d| ≤ bound s n H ω d := by
  rw [leg,bound,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (le_shortMax s n H d ω v.property (le_min p l)) (sqrt_nonneg _)

theorem leg_forward (a : t ≤ u) (p : u ≤ t + H)
    (l : u ≤ (classAt s n ω v).card) (d : Fin 3) :
    |leg s n ω v u d - leg s n ω v t d| ≤ bound s n H ω d := by
  have e : classAt s n ω ((physical s n ω)^[t] v) = classAt s n ω v :=
    (class_eq ..).mp ⟨t,rfl⟩
  have b := leg_add s n ω v t (u-t) d
  rw [Nat.add_sub_of_le a] at b
  rw [b,add_sub_cancel_left]
  exact leg_budget _ _ (by omega) (by rw [e]; omega)

theorem leg_distance (a : |(t:ℝ)/V n - u/V n| ≤ H/V n)
    (b : t ≤ (classAt s n ω v).card) (c : u ≤ (classAt s n ω v).card) (d : Fin 3) :
    |leg s n ω v t d - leg s n ω v u d| ≤ bound s n H ω d := by
  rw [← sub_div,abs_div,abs_of_pos (V_pos n),div_le_div_iff_of_pos_right (V_pos n),abs_le] at a
  rcases le_total u t with g|g
  · apply leg_forward g _ b
    exact_mod_cast (by linarith only [a.2] : (t:ℝ) ≤ u + H)
  rw [abs_sub_comm]
  apply leg_forward g _ c
  exact_mod_cast (by linarith only [a.1] : (u:ℝ) ≤ t + H)


theorem leg_step (s : ℝ) (n : ℕ) (ω : Ω) (v : Point 3 n) (t : ℕ) (d : Fin 3) :
    leg s n ω v (t+1) d - leg s n ω v t d =
      (lift s n ω ((box s n ω)^[t] v.val) d:ℝ) / √(V n) := by
  rw [leg,leg,PD3.S,PD3.S,sum_range_succ,Pi.add_apply,Int.cast_add,add_div,add_sub_cancel_left]

theorem leg_interp (e : classAt s n ω v = cycleAt s n ω j)
    (p : 0 < H) (u : unitInterval) (d : Fin 3) :
    |pathAt s n ω j v.val u d - leg s n ω v (tick u (lengthAt s n ω j)) d| ≤
      bound s n H ω d := by
  let l := lengthAt s n ω j
  let t := tick u l
  have b := tick_start u l
  have c := tick_end u l
  change (t:ℝ) ≤ (u:ℝ)*l at b
  change (u:ℝ)*l ≤ t+1 at c
  rcases (tick_le u l).eq_or_lt with a|a
  · have y : 0 < (l:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (by
      rw [← e]; exact ⟨_,self_mem _ v.property⟩))
    rw [show t = l from a] at b
    have h : u = 1 := Subtype.ext (u.2.2.antisymm
      (le_of_mul_le_mul_right (by rw [one_mul]; exact b) y))
    change |pathAt s n ω j v.val u d - leg s n ω v (tick u l) d| ≤ _
    rw [a,h,pathAt,linearPath_end]
    change |leg s n ω v l d - leg s n ω v l d| ≤ _
    rw [sub_self,abs_zero]; exact bound_nn ..
  have g : t+1 ≤ (classAt s n ω v).card := by rw [e]; exact a
  have r := leg_forward (v := v) (Nat.le_succ t) (Nat.add_le_add_left p t) g d
  rw [leg_step] at r
  have w : |(u:ℝ)*l-t| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  change |pathAt s n ω j v.val u d - leg s n ω v t d| ≤ _
  rw [path_interp _ _ _ _ _ _ _ t a b c,leg,add_div,add_sub_cancel_left,mul_div_assoc,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) w).trans r


end ArcRoot

end PD3
