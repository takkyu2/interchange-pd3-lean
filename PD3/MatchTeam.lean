module

public import PD3.MatchAward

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

variable {δ β σ : ℝ} {ok : Both n t s m → Prop}

def team (A : Setup) (ρ σ : ℝ) (l : List (Indices 3 n s m))
    (L : List (Indices 3 t s m)) (H : ℕ) (ok : Both n t s m → Prop) :
    Panel (Both n t s m) s m :=
  ⟨pooled n t s ρ σ A.p m,Sum.elim (fun x => ⟨n,l,x⟩) (fun y => ⟨t,L,y⟩),
    ok,sign,H,A⟩

theorem left (A : Setup) (ρ σ : ℝ) (l : List (Indices 3 n s m))
    (L : List (Indices 3 t s m)) (H : ℕ) (ok : Both n t s m → Prop) :
    (team A ρ σ l L H ok).Includes l Sum.inl := fun _ => rfl

theorem right (A : Setup) (ρ σ : ℝ) (l : List (Indices 3 n s m))
    (L : List (Indices 3 t s m)) (H : ℕ) (ok : Both n t s m → Prop) :
    (team A ρ σ l L H ok).Includes L Sum.inr := fun _ => rfl

theorem team_actual (h : (team A ρ σ l L H ok).ClearFor D B)
    (a : Funded A β ρ l) (b : Funded A β σ L) (α : Fin 3) (R : ℕ) :
    let P := team A ρ σ l L H ok
    P.prob.E (P.actual α R) ≤ volume R * (5*β) := by
  let P := team A ρ σ l L H ok
  change (pooled n t s ρ σ A.p m).E (P.actual α R) ≤ _
  rw [pooled,half_E,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add ((left A ρ σ l L H ok).actual_mean h a α R)
    ((right A ρ σ l L H ok).actual_mean h b α R)).trans_eq (by ring)

theorem team_supply (h : (team A ρ σ l L H ok).ClearFor D B)
    (a : Funded A β ρ l) (b : Funded A β σ L) (α : Fin 3) (R : ℕ) :
    let P := team A ρ σ l L H ok
    P.prob.E (P.supply α R) ≤ volume R * (25*β) := by
  dsimp only
  unfold supply
  rw [Law.add,Law.const_mul,account_total]
  linarith only [team_actual h a b α R]

theorem volume_mono (h : B ≤ R) : volume B ≤ volume R := by
  simp only [volume_eq]
  gcongr

theorem team_award (h : (team A ρ σ l L H ok).ClearFor D (R+3))
    (a : Funded A β ρ l) (b : Funded A β σ L) (vr : 0 < R) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hb : 0 ≤ β) (α : Fin 3) :
    let P := team A ρ σ l L H ok
    P.prob.E (P.award α R δ) ≤ δ * (65000 * volume (R+2) * β) := by
  let P := team A ρ σ l L H ok
  have w : P.prob.E (P.award α R δ) ≤
      δ * (1500*volume R * β + 2501 * P.prob.E (P.supply α (R+2))) := by
    change (pooled n t s ρ σ A.p m).E (P.award α R δ) ≤
      δ * (1500*volume R * β + 2501 * (pooled n t s ρ σ A.p m).E (P.supply α (R+2)))
    rw [pooled,half_E,half_E,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (add_le_add ((left A ρ σ l L H ok).award_mean h a vr hd hu α)
      ((right A ρ σ l L H ok).award_mean h b vr hd hu α)).trans_eq (by
        simp only [P, show (team A ρ σ l L H ok).setup = A from rfl]
        ring)
  refine w.trans (mul_le_mul_of_nonneg_left ?_ hd)
  have t := volume_mono (show R ≤ R+2 by omega)
  linarith only [team_supply h a b α (R+2),
    mul_le_mul_of_nonneg_right t hb,mul_nonneg (volume_pos (R+2)).le hb]

end Panel
end Gap.Sync

end PD3
