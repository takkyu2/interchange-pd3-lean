module

public import PD3.MatchRemainder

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

open Wind CurrentBand
variable {h : ℕ} {β σ δ ε : ℝ} {ok : Both n t s m → Prop}

open Canopy

def tollFactor (A : Setup) (s β : ℝ) := 8*β + wire A s + 1

theorem Accurate.rem_mean (a : Accurate A β ρ (δ^2) h l) (d : 0 < δ)
    (q : 4/logSide n ≤ δ^2) (α : Fin 3) :
    2 * |(lot n s ρ A.p m).E (smoothError A l α h)| ≤ δ * tollFactor A s β * V n := by
  let μ := lot n s ρ A.p m
  have r := μ.mono (remainder_bound a.1.1 a.2.1 d α)
  rw [Law.const_mul,Law.add,Law.add,Law.const_mul,Law.mul_const,Law.mul_const] at r
  have hs := a.1.1.2.2.2.2.2.2.2.1
  have hp := a.1.1.2.2.2.2.2.2.2.2.1
  have z := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (a.1.2.2.2.2.2.2.2.1 α) (by positivity : 0 ≤ 8*δ^2))
      (mul_le_mul_of_nonneg_right (a.price α)
        (by unfold wire Probe.wireLoss; positivity : 0 ≤ wire A s)))
    ((a.1.2.2.2.2.2.1 α).trans (mul_le_mul_of_nonneg_right q (V_pos n).le))
  apply le_of_mul_le_mul_left _ d
  rw [← mul_assoc, mul_comm δ (2:ℝ)]
  exact ((mul_le_mul_of_nonneg_left (exp_abs μ _) (by positivity)).trans
    (r.trans z)).trans_eq (by unfold tollFactor; ring)

def income (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3) (o : draw n s m) :=
  if Pool.usable A l o then referenceMean (table n s m) (direction α) A.p o else 0

theorem Accurate.income_mean (a : Accurate A β ρ (δ^2) h l) (d : 0 < δ)
    (q : 4/logSide n ≤ δ^2) (α : Fin 3) (z : Vec) :
    let μ := lot n s ρ A.p m
    |(rooted μ).E (smoothed A l α h z) - μ.E (income A l α) / V n| ≤ δ * tollFactor A s β := by
  intro μ
  rw [root_mean]
  simp only [smoothed_total a.1.1 α a.room,Law.add,Law.const_mul]
  unfold income
  rw [← sub_div,add_sub_cancel_left,abs_div,abs_of_pos (V_pos n),abs_mul,abs_of_pos
    (by norm_num : (0:ℝ) < 2),div_le_iff₀ (V_pos n)]
  exact a.rem_mean d q α

def referenceRate (A : Setup) (ρ : ℝ) (s : ℝ) (n m : ℕ) :=
  (lot n s ρ A.p m).E (referenceMean (table n s m) (direction 0) A.p) / V n

theorem income_gap (a : Funded A β ρ l)
    (e : missed A.B A.r n * (stormCost s A.p * V n^7) ≤ 1) :
    |(lot n s ρ A.p m).E (income A l 0) / V n - referenceRate A ρ s n m| ≤ 1 / V n := by
  let μ := lot n s ρ A.p m
  let f := referenceMean (table n s m) (direction 0) A.p
  have hn (o : draw n s m) : 0 ≤ f o := reference_nn o
  have u : μ.E (income A l 0) ≤ μ.E f := μ.mono fun o => by
    unfold income
    split
    · exact le_rfl
    exact hn o
  obtain ⟨_,_,_,_,_,_,_,_,hp,hf,hq,_⟩ := a.1
  have i := storm_moment (ρ*V n) hq hp a.2.1 hf (f := direction 0) (dir_bound 0) a.2.2.1
  rw [vol_eq] at i
  have r : μ.E f ≤ μ.E (income A l 0) + 1 := outside_cost μ
    (fun o => by unfold income; split; exact hn o; exact le_rfl)
    (fun o _ h => (show f o = income A l 0 o from (ite_eq_left h).symm).le)
    a.2.2.2.1 i e
  rw [referenceRate,← sub_div,abs_div,abs_of_pos (V_pos n)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by change -1 ≤ μ.E (income A l 0) - μ.E f; linarith,
    by change μ.E (income A l 0) - μ.E f ≤ 1; linarith⟩) (V_pos n).le

theorem Accurate.reference_gap (a : Accurate A β ρ (δ^2) h l) (d : 0 < δ)
    (q : 4/logSide n ≤ δ^2) (e : missed A.B A.r n * (stormCost s A.p * V n^7) ≤ 1)
    (z : Vec) :
    |(rooted (lot n s ρ A.p m)).E (smoothed A l 0 h z) - referenceRate A ρ s n m| ≤
      δ * tollFactor A s β + 1/V n :=
  (abs_sub_le _ _ _).trans (add_le_add (a.income_mean d q 0 z) (income_gap a.1 e))

end Panel
end Gap.Sync

end PD3
