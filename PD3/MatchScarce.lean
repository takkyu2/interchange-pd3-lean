module

public import PD3.MatchReserve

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

variable {β σ δ ε : ℝ} {ok : Both n t s m → Prop}

def Scarce (μ : Law Ω) (δ : ℝ) (w : Ω → ℝ) :=
  0 < δ ∧ δ ≤ 1 ∧ (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ 1) ∧ μ.E w ≤ δ^8

theorem scarce_load {μ : Law Ω} {w : Ω → ℝ} (h : Scarce μ δ w)
    {f : Ω → ℝ} (nn : ∀ x, 0 ≤ f x) {c : ℝ} (e : μ.E (fun x => f x ^ 2) ≤ c) :
    μ.E (fun x => w x * f x) ≤ δ^2 * (c+1) := by
  obtain ⟨q,y,u,d,b⟩ := h
  refine le_trans (b := μ.E fun x => δ^2 * f x ^ 2 + w x * (δ^2)⁻¹)
    (μ.mono fun x => ?_) ?_
  · by_cases a : f x ≤ (δ^2)⁻¹
    · exact (mul_le_mul_of_nonneg_left a (u x)).trans (le_add_of_nonneg_left (by positivity))
    have z : 1 ≤ δ^2 * f x := by
      have g : (δ^2)⁻¹ ≤ f x := le_of_not_ge a
      rwa [← one_div,div_le_iff₀' (by positivity)] at g
    refine (mul_le_mul_of_nonneg_right ((d x).trans z) (nn x)).trans ?_
    rw [mul_assoc,← pow_two]
    exact le_add_of_nonneg_right (mul_nonneg (u x) (by positivity))
  rw [Law.add,Law.const_mul,Law.mul_const,mul_add,mul_one]
  refine add_le_add (mul_le_mul_of_nonneg_left e (by positivity)) ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),← pow_add]
  exact b.trans (pow_le_pow_of_le_one q.le y (by decide))

theorem scarce_distance (a : Funded A β ρ l) (b : Funded A β σ L) (ok : Both n t s m → Prop)
    (H : ℕ) (α : Fin 3) {f w : Both n t s m → ℝ} {c : ℝ}
    (v : Vec)
    (h : Scarce (pooled n t s ρ σ A.p m) δ w)
    (e : (pooled n t s ρ σ A.p m).E (fun x => f x ^ 8) ≤ c) :
    let P := team A ρ σ l L H ok
    P.prob.E (fun x => w x * (f x * P.passage α v x)) ≤ δ * (β+c+1) := by
  intro P
  obtain ⟨d,r,y,j,u⟩ := h
  let T x := max 0 (|f x * P.passage α v x| - 1/δ^7)
  refine le_trans (b := P.prob.E fun x => T x + w x * (1/δ^7)) (P.prob.mono fun x => ?_) ?_
  · have a₀ : 0 ≤ T x := le_max_left _ _
    have l₁ : f x * P.passage α v x ≤ T x + 1/δ^7 :=
      (le_abs_self _).trans (sub_le_iff_le_add.mp (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_left l₁ (y x)).trans
      (by rw [mul_add]; exact add_le_add (mul_le_of_le_one_left a₀ (j x)) le_rfl)
  rw [Law.add,Law.mul_const,mul_add,mul_one]
  refine add_le_add ((team_reserve a b ok H α f d v).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl e) d.le)) ?_
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm,← pow_succ]
  exact u

theorem scarce_spreads (a : Funded A β ρ l) (b : Funded A β σ L) (ok : Both n t s m → Prop)
    (H : ℕ) (α : Fin 3) {f w : Both n t s m → ℝ} {c : ℝ}
    (z : Vec) (R : ℕ)
    (h : Scarce (pooled n t s ρ σ A.p m) δ w)
    (e : (pooled n t s ρ σ A.p m).E (fun x => f x ^ 8) ≤ c) :
    let P := team A ρ σ l L H ok
    P.prob.E (fun x => w x * (f x * P.spreads α z R x)) ≤
      volume R * (δ * (β+c+1)) := by
  intro P
  simp only [spreads,fieldSum,mul_sum]
  rw [Law.sum,← volume_cube z,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun u _ => scarce_distance a b ok H α u h e

end Panel
end Gap.Sync

end PD3
