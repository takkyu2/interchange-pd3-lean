module

public import PD3.MatchHits
public import PD3.MatchClip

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

variable {δ a β σ : ℝ} {F : Cube B → Ω → Prop} {ok : Both n t s m → Prop}

def Calm (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (δ a : ℝ) (F : Cube B → Ω → Prop) :=
  (∀ c, P.prob.prob (F c) ≤ a^4) ∧
    ∀ j : Label B s m, ∀ ω, 0 < P.prob.mass ω → P.focus j ω → ¬F j.1.1 ω →
      P.picked ω ∧ 2*|P.pre α j ω| ≤ δ*R

def impact (P : Panel Ω s m) (α : Fin 3) (j : Label B s m) (ω : Ω) :=
  (Law.coin P.setup.p).E fun b => |P.mixed α j b ω|

def costAt (P : Panel Ω s m) (a : ℝ) (F : Cube B → Ω → Prop) (j : Label B s m) (ω : Ω) :=
  (a^2 + ind (F j.1.1 ω)) * ind (P.focus j ω)

theorem Calm.item_bound (f : P.Calm α R δ a F) (p : 0 < a) (m₀ : 2 ≤ a*(δ*R))
    (h : B+1 ≤ P.width) (j : Label B s m) (v : 0 < P.prob.mass ω) (b : Bool) :
    a*|P.mixed α j b ω| ≤
      P.costAt a F j ω + a^2 * (P.mixed α j b ω)^2 +
      ind (P.picked ω) * sliced (δ*R) (P.pre α j ω) (P.mixed α j b ω) := by
  have w : 0 ≤ ind (P.picked ω) * sliced (δ*R) (P.pre α j ω) (P.mixed α j b ω) :=
    mul_nonneg (ind_mem _).1 (sq_nonneg _)
  rw [costAt]
  by_cases g : P.focus j ω
  · rw [ind_true g,mul_one]
    by_cases c : F j.1.1 ω
    · rw [ind_true c]
      exact le_add_of_le_of_nonneg ((from_square a (P.mixed α j b ω)).trans_eq (by ring)) w
    obtain ⟨q,t⟩ := f.2 j ω v g c
    rw [ind_false c,ind_true q,one_mul]
    exact (from_slice p m₀ _ (P.mixed α j b ω) t).trans_eq (by ring)
  apply le_add_of_le_of_nonneg _ w
  rw [ind_false g,mul_zero,P.mixed_out α j b ω h g]
  simp

theorem Calm.impact_le (f : P.Calm α R δ a F) (p : 0 < a) (m₀ : 2 ≤ a*(δ*R))
    (h : B+1 ≤ P.width) (g : P.Bounded) (j : Label B s m) (v : 0 < P.prob.mass ω) :
    a * P.impact α j ω ≤
      P.costAt a F j ω + a^2 * (4 * P.budget α j ω) +
      ind (P.picked ω) * P.part α R δ j ω := by
  have t := (Law.coin P.setup.p).mono (f.item_bound p m₀ h j v)
  rw [Law.const_mul,Law.add,Law.add,Law.const,Law.const_mul,Law.const_mul] at t
  exact t.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (P.mixed_square g v α j) (sq_nonneg a))) le_rfl)

def effect (P : Panel Ω s m) (α : Fin 3) (B : ℕ) (ω : Ω) :=
  ∑ j : Label B s m, P.impact α j ω

def losses (P : Panel Ω s m) (a : ℝ) (F : Cube B → Ω → Prop) (ω : Ω) :=
  ∑ c, (a^2 + ind (F c ω)) * P.countAt c ω

theorem costAt_sum (P : Panel Ω s m) (a : ℝ) (F : Cube B → Ω → Prop) (ω : Ω) :
    (∑ j, P.costAt a F j ω) = P.losses a F ω := by
  simp only [costAt,losses,Fintype.sum_prod_type,countAt,mul_sum]

theorem Calm.effect_sum (f : P.Calm α R δ a F) (h : P.ClearFor D (R+3))
    (p : 0 < a) (m₀ : 2 ≤ a*(δ*R)) (r : 4*(B+1) ≤ R) (v : 0 < P.prob.mass ω) :
    a * P.effect α B ω ≤
      P.losses a F ω + a^2 * (4 * P.account α B ω) + 2 * P.award α R δ ω := by
  have c := h.2.1
  unfold Depth.span at c
  have t := sum_le_sum (s := univ) fun j _ =>
    f.impact_le p m₀ (by omega) h.2.2.2 j v
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,costAt_sum,← mul_sum,← mul_sum,← mul_sum] at t
  refine t.trans (add_le_add le_rfl ?_)
  by_cases q : P.picked ω
  · rw [ind_true q,one_mul]
    exact part_sum h q r α δ
  rw [ind_false q,award,ite_eq_right q,zero_mul,mul_zero]

end Panel
end Gap.Sync

end PD3
