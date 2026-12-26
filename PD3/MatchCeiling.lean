module

public import PD3.MatchPre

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

variable {β σ a τ : ℝ} {ok : Both n t s m → Prop}

theorem distance_sum (u : Ready A l) (α : Fin 3) (o : draw n s m) :
    (∑ y, distance A l α (o,y)) ≤ provision A l α o + 2*V n := by
  have t := guard_cut u α o (fun _ => 1) (show (0:ℝ) < 1 by norm_num)
  simp only [one_pow,one_div,inv_one,one_mul,sum_const,nsmul_eq_mul,mul_one,card_univ] at t
  have w := sum_le_sum (s := univ) fun y _ => (le_max_right 0
    (|distance A l α (o,y)| - 1))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ] at w
  have k : (Fintype.card (Point 3 n):ℝ) = V n := vol_eq n
  rw [k] at t w
  linarith only [t,w,sum_le_sum (s := univ) (fun y _ => le_abs_self (distance A l α (o,y)))]

theorem distance_mean (u : Funded A β ρ l) (α : Fin 3) :
    (rooted (lot n s ρ A.p m)).E (distance A l α) ≤ β + 2 := by
  rw [root_mean,div_le_iff₀ (V_pos n)]
  refine (Law.mono _ (distance_sum u.1 α)).trans ?_
  rw [Law.add,Law.const]
  linarith only [u.2.2.2.2.2.2.2.2 α]

theorem spread_mean (u : Funded A β ρ l) (v : Funded A β σ L) (H : ℕ)
    (ok : Both n t s m → Prop) (α : Fin 3) (z : Vec) :
    let P := team A ρ σ l L H ok
    P.prob.E (P.spreadAt α z) ≤ β + 2 := by
  have h := (root_fixed (lot n s ρ A.p m)).1 z (distance A l α)
  have j := (root_fixed (lot t s σ A.p m)).1 z (distance A L α)
  dsimp only [team,pooled]
  rw [half_E,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add (h.trans_le (distance_mean u α))
    (j.trans_le (distance_mean v α))).trans_eq (by ring)

theorem team_window (A : Setup) (ρ σ : ℝ) (l : List (Indices 3 n s m))
    (L : List (Indices 3 t s m)) (H : ℕ) (ok : Both n t s m → Prop) :
    (team A ρ σ l L H ok).window = view walk rawAt H := by
  funext x; cases x <;> rfl

theorem team_slope (A : Setup) (ρ σ : ℝ) (l : List (Indices 3 n s m))
    (L : List (Indices 3 t s m)) (H : ℕ) (ok : Both n t s m → Prop)
    (α : Fin 3) (z : Vec) :
    (team A ρ σ l L H ok).slopeAt α z =
      fun x => profile A l L α (walk z x) - profile A l L α x := by
  funext x; cases x <;> rfl

theorem ceiling_mean (u : Funded A β ρ l) (v : Funded A β σ L)
    (f : Flat (pooled n t s ρ σ A.p m) (profile A l L α) ok R H τ)
    (e : Close R 0 z) :
    let P := team A ρ σ l L H ok
    P.prob.E (P.ceiling α z) ≤ 48*R*τ + 2*(β+2) := by
  dsimp only
  unfold ceiling
  rw [Law.add,Law.const_mul,avg_total]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (spread_mean u v H ok α z) zero_le_two)
  unfold mix
  rw [team_window,team_slope]
  exact f.2.2 z e

def breach (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (a : ℝ) (c : Cube B) (ω : Ω) :=
  ¬P.keep ω ∨ ∃ z, Close 1 c.val z ∧ a^2*R < 2 * P.ceiling α z ω

theorem high_prob (P : Panel Ω s m) (α : Fin 3) (z : Vec)
    {b U : ℝ} (p : 0 < b) (f : 2 * P.prob.E (P.ceiling α z) ≤ U * b) :
    P.prob.prob (fun ω => b < 2 * P.ceiling α z ω) ≤ U := by
  rw [← mul_le_mul_iff_of_pos_right p,Law.prob,← Law.mul_const]
  refine le_trans ?_ f
  rw [← Law.const_mul]
  refine P.prob.mono fun w => ?_
  by_cases q : b < 2 * P.ceiling α z w
  · rw [ind_true q,one_mul]; exact q.le
  rw [ind_false q,zero_mul]
  exact mul_nonneg zero_le_two (P.ceiling_nn ..)

theorem breach_prob (P : Panel Ω s m) (α : Fin 3) (c : Cube B)
    (g : B+1 ≤ R) (p : 0 < a^2*R)
    (f : ∀ z, Close R 0 z → 2 * P.prob.E (P.ceiling α z) ≤ (a^4/54) * (a^2*R))
    (e : P.prob.prob (fun x => ¬P.keep x) ≤ a^4/2) :
    P.prob.prob (P.breach α R a c) ≤ a^4 := by
  refine (Alarm.or_le _ _ _).trans ((add_le_add e ?_).trans_eq (add_halves (a^4)))
  refine (P.prob.prob_le_sum (cube c.val 1)
    (fun z ω => a^2*R < 2 * P.ceiling α z ω) ?_).trans ?_
  · rintro x ⟨z,h,t⟩
    exact ⟨z,in_cube.mpr h,t⟩
  refine (sum_le_card_nsmul _ _ (a^4/54) fun z h => P.high_prob α z p
    (f z (((in_cube.mp c.property).tri (in_cube.mp h)).mono g))).trans_eq ?_
  rw [cube_card,nsmul_eq_mul]
  norm_num
  ring

end Panel
end Gap.Sync

end PD3
