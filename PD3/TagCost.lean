module

public import PD3.TagWindow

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
variable {δ β σ τ a : ℝ} {ok : Both n t s m → Prop} {tag : Both n t s m → ℝ}

def tilt (tag : Both n t s m → ℝ) (A : Setup) (ρ σ : ℝ) (l : List (Indices 3 n s m))
    (L : List (Indices 3 t s m)) (H : ℕ) (ok : Both n t s m → Prop) :
    Panel (Both n t s m) s m :=
  { team A ρ σ l L H ok with tag := tag }

theorem tilt_left (tag : Both n t s m → ℝ) (A : Setup) (ρ σ : ℝ) (l : List (Indices 3 n s m))
    (L : List (Indices 3 t s m)) (H : ℕ) (ok : Both n t s m → Prop) :
    (tilt tag A ρ σ l L H ok).Includes l Sum.inl := fun _ => rfl

theorem tilt_right (tag : Both n t s m → ℝ) (A : Setup) (ρ σ : ℝ) (l : List (Indices 3 n s m))
    (L : List (Indices 3 t s m)) (H : ℕ) (ok : Both n t s m → Prop) :
    (tilt tag A ρ σ l L H ok).Includes L Sum.inr := fun _ => rfl

theorem tilt_actual (h : (tilt tag A ρ σ l L H ok).ClearFor D B)
    (a : Funded A β ρ l) (b : Funded A β σ L) (α : Fin 3) (R : ℕ) :
    let P := tilt tag A ρ σ l L H ok
    P.prob.E (P.actual α R) ≤ volume R * (5*β) := by
  let P := tilt tag A ρ σ l L H ok
  change (pooled n t s ρ σ A.p m).E (P.actual α R) ≤ _
  rw [pooled,half_E,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add ((tilt_left tag A ρ σ l L H ok).actual_mean h a α R)
    ((tilt_right tag A ρ σ l L H ok).actual_mean h b α R)).trans_eq (by ring)

theorem tilt_supply (h : (tilt tag A ρ σ l L H ok).ClearFor D B)
    (a : Funded A β ρ l) (b : Funded A β σ L) (α : Fin 3) (R : ℕ) :
    let P := tilt tag A ρ σ l L H ok
    P.prob.E (P.supply α R) ≤ volume R * (25*β) := by
  dsimp only
  unfold supply
  rw [Law.add,Law.const_mul,account_total]
  linarith only [tilt_actual h a b α R]

theorem tilt_award (h : (tilt tag A ρ σ l L H ok).ClearFor D (R+3))
    (a : Funded A β ρ l) (b : Funded A β σ L) (vr : 0 < R) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hb : 0 ≤ β) (α : Fin 3) :
    let P := tilt tag A ρ σ l L H ok
    P.prob.E (P.award α R δ) ≤ δ * (65000 * volume (R+2) * β) := by
  let P := tilt tag A ρ σ l L H ok
  have w : P.prob.E (P.award α R δ) ≤
      δ * (1500*volume R * β + 2501 * P.prob.E (P.supply α (R+2))) := by
    change (pooled n t s ρ σ A.p m).E (P.award α R δ) ≤
      δ * (1500*volume R * β + 2501 * (pooled n t s ρ σ A.p m).E (P.supply α (R+2)))
    rw [pooled,half_E,half_E,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (add_le_add ((tilt_left tag A ρ σ l L H ok).award_mean h a vr hd hu α)
      ((tilt_right tag A ρ σ l L H ok).award_mean h b vr hd hu α)).trans_eq (by
        simp only [P, show (tilt tag A ρ σ l L H ok).setup = A from rfl]
        ring)
  refine w.trans (mul_le_mul_of_nonneg_left ?_ hd)
  have t := volume_mono (show R ≤ R+2 by omega)
  linarith only [tilt_supply h a b α (R+2),
    mul_le_mul_of_nonneg_right t hb,mul_nonneg (volume_pos (R+2)).le hb]

variable {F : Cube B → Both n t s m → Prop}
theorem tilt_losses (h : (tilt tag A ρ σ l L H ok).Calm α R δ a F) (u : Funded A β ρ l)
    (v : Funded A β σ L) (p : 0 < a) :
    let P := tilt tag A ρ σ l L H ok
    P.prob.E (P.losses a F) ≤ volume B * (a^2 * (2*(4 * clockCost s A.p 2)+2)) := by
  dsimp only
  unfold losses
  rw [Law.sum]
  refine (sum_le_sum (s := univ) (fun c _ =>
    rare_payment _ p (team_count u v ok H c) (h.1 c))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  rfl

theorem tilt_effect {F : Cube (R/8) → Both n t s m → Prop}
    (h : (tilt tag A ρ σ l L H ok).Calm α R (a^2) a F)
    (g : (tilt tag A ρ σ l L H ok).ClearFor D (R+3))
    (u : Funded A β ρ l) (v : Funded A β σ L) (hb : 0 ≤ β)
    (p : 0 < a) (z : a ≤ 1) (q : 8 ≤ R) (r : 2 ≤ a * (a^2*R)) :
    let P := tilt tag A ρ σ l L H ok
    P.prob.E (P.effect α (R/8)) ≤ volume (R/8) * (a * price A s β) := by
  let P := tilt tag A ρ σ l L H ok
  have w := P.prob.mono_on (fun ω t => h.effect_sum g p r (inner_box q).1 t)
  rw [Law.const_mul,Law.add,Law.add,Law.const_mul,Law.const_mul,Law.const_mul,account_total] at w
  apply le_of_mul_le_mul_left _ p
  have j : a^2 ≤ 1 := pow_le_one₀ p.le z
  have k := tilt_award g u v (by omega) (sq_nonneg _) j hb α
  refine w.trans ((add_le_add (add_le_add (tilt_losses h u v p)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (tilt_actual g u v α (R/8)) (by norm_num)) (sq_nonneg a)))
    (mul_le_mul_of_nonneg_left k (by norm_num))).trans ?_)
  unfold price
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (inner_box q).2 hb) (sq_nonneg a)]
end Panel
end Gap.Sync

end PD3
