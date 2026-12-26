module

public import PD3.MatchAlarm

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

variable {δ a β σ : ℝ} {ok : Both n t s m → Prop} {F : Cube B → Both n t s m → Prop}

theorem losses_mean (h : (team A ρ σ l L H ok).Calm α R δ a F) (u : Funded A β ρ l)
    (v : Funded A β σ L) (p : 0 < a) :
    let P := team A ρ σ l L H ok
    P.prob.E (P.losses a F) ≤ volume B * (a^2 * (2*(4 * clockCost s A.p 2)+2)) := by
  dsimp only
  unfold losses
  rw [Law.sum]
  refine (sum_le_sum (s := univ) (fun c _ =>
    rare_payment _ p (team_count u v ok H c) (h.1 c))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  rfl

theorem inner_box (h : 8 ≤ R) : 4*(R/8+1) ≤ R ∧
    volume (R+2) ≤ 8000*volume (R/8) := by
  refine ⟨by omega,?_⟩
  have t : 2*((R:ℝ)+2)+1 ≤ 20*(2*((R/8:ℕ):ℝ)+1) := by
    exact_mod_cast (by omega : 2*(R+2)+1 ≤ 20*(2*(R/8)+1))
  rw [volume_eq,volume_eq,Nat.cast_add,Nat.cast_ofNat]
  exact (pow_le_pow_left₀ (by positivity) t 3).trans_eq (by ring)

def price (A : Setup) (s β : ℝ) := 8*clockCost s A.p 2 + 2 + 1040000020*β

theorem price_pos (A : Setup) (s : ℝ) (u : 0 ≤ β) : 0 < price A s β := by
  have h := cost_positive s A.p 2
  unfold price
  positivity

theorem team_effect {F : Cube (R/8) → Both n t s m → Prop}
    (h : (team A ρ σ l L H ok).Calm α R (a^2) a F)
    (g : (team A ρ σ l L H ok).ClearFor D (R+3))
    (u : Funded A β ρ l) (v : Funded A β σ L) (hb : 0 ≤ β)
    (p : 0 < a) (z : a ≤ 1) (q : 8 ≤ R) (r : 2 ≤ a * (a^2*R)) :
    let P := team A ρ σ l L H ok
    P.prob.E (P.effect α (R/8)) ≤ volume (R/8) * (a * price A s β) := by
  let P := team A ρ σ l L H ok
  have w := P.prob.mono_on (fun ω t => h.effect_sum g p r (inner_box q).1 t)
  rw [Law.const_mul,Law.add,Law.add,Law.const_mul,Law.const_mul,Law.const_mul,account_total] at w
  apply le_of_mul_le_mul_left _ p
  have j : a^2 ≤ 1 := pow_le_one₀ p.le z
  have k := team_award g u v (by omega) (sq_nonneg _) j hb α
  refine w.trans ((add_le_add (add_le_add (losses_mean h u v p)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (team_actual g u v α (R/8)) (by norm_num)) (sq_nonneg a)))
    (mul_le_mul_of_nonneg_left k (by norm_num))).trans ?_)
  unfold price
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (inner_box q).2 hb) (sq_nonneg a)]

end Panel
end Gap.Sync

end PD3
