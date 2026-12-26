module

public import PD3.MatchGroup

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

variable {δ β : ℝ} {J : Root n s m → Ω}

def Includes (P : Panel Ω s m) (l : List (Indices 3 n s m)) (J : Root n s m → Ω) :=
  ∀ x, P.src (J x) = ⟨n,l,x⟩

def ClearFor (P : Panel Ω s m) (D : Depth) (R : ℕ) :=
  P.Fits D R ∧ D.span R ≤ P.width ∧ D.step+1 ≤ P.width ∧ P.Bounded

theorem Includes.uses (e : P.Includes l J) (h : P.ClearFor D R)
    (a : P.keep (J x)) : P.Uses D R (J x) l x := by
  have g := h.1 _ a
  rw [e] at g
  exact ⟨h.1,g.1,h.2.1,h.2.2.1,g.2,by rw [window,e]⟩

def actual (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (ω : Ω) :=
  ind (P.keep ω) * charges P.setup α R (P.src ω).2.2

def account (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (ω : Ω) :=
  ∑ j : Label R s m, P.budget α j ω

theorem account_nn (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (ω : Ω) :
    0 ≤ P.account α R ω := sum_nonneg fun _ _ => budget_nonneg ..

theorem account_total (P : Panel Ω s m) (α : Fin 3) (R : ℕ) :
    P.prob.E (P.account α R) = P.prob.E (P.actual α R) := by
  unfold account budget actual charges
  simp_rw [mul_sum]
  rw [Law.sum,Law.sum]
  exact sum_congr rfl fun _ _ => avg_total ..

def supply (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (ω : Ω) :=
  P.actual α R ω + 4 * P.account α R ω

theorem supply_nn (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (ω : Ω) :
    0 ≤ P.supply α R ω :=
  add_nonneg (mul_nonneg (ind_mem _).1 (charges_nn ..)) (mul_nonneg (by norm_num) (account_nn ..))

theorem Includes.actual_sum (e : P.Includes l J) (h : P.ClearFor D H)
    (a : Ready P.setup l) (α : Fin 3) (R : ℕ) (o : draw n s m) :
    (∑ y, P.actual α R (J (o,y))) ≤ volume R * (5 * prize P.setup l α o) := by
  by_cases q : Pool.usable P.setup l o
  · refine (sum_le_sum fun y _ => ?_).trans (charges_le a q α R)
    rw [actual,e]
    exact mul_le_of_le_one_left (charges_nn ..) (ind_mem _).2
  have z (y : Point 3 n) : ¬P.keep (J (o,y)) := fun t => q (e.uses h t).2.1.1
  simp only [actual,ind_false (z _),zero_mul,sum_const_zero]
  exact mul_nonneg (volume_pos _).le (mul_nonneg (by norm_num) (prize_nn a ..))

theorem root_mean {μ : Law (draw n s m)} (f : Root n s m → ℝ) :
    (rooted μ).E f = μ.E (fun o => ∑ y, f (o,y)) / V n := by
  rw [rooted,Law.pair_E,div_eq_mul_inv,← Law.mul_const]
  exact μ.congr fun o => by rw [uniform_E,vol_eq,div_eq_mul_inv]

theorem Includes.actual_mean (e : P.Includes l J) (h : P.ClearFor D H)
    (a : Funded P.setup β ρ l) (α : Fin 3) (R : ℕ) :
    (rooted (lot n s ρ P.setup.p m)).E (fun x => P.actual α R (J x)) ≤ volume R * (5*β) := by
  rw [root_mean,div_le_iff₀ (V_pos n)]
  refine (Law.mono _ (e.actual_sum h a.1 α R)).trans ?_
  rw [Law.const_mul,Law.const_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (a.2.2.2.2.2.2.2.1 α) (by norm_num : (0:ℝ) ≤ 5)) (volume_pos R).le).trans_eq (by ring)

end Panel
end Gap.Sync

end PD3
