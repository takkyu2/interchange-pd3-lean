module

public import PD3.BlendRemainder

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
set_option synthInstance.maxSize 1024

open Canopy
theorem Accurate.dual_rem (a : Accurate A β ρ (δ^2) h l) (d : 0 < δ)
    (q : 4/logSide n ≤ δ^2) (ι α : Fin 3)
    {f : draw n s m → ℝ} (v : ∀ o, |f o| ≤ 1) :
    2 * |(lot n s ρ A.p m).E (fun o => f o * dualError A l ι α h o)| ≤ δ * tollFactor A s β * V n := by
  let μ := lot n s ρ A.p m
  have r := μ.mono (dual_remainder a.1.1 a.2.1 d ι α)
  rw [Law.const_mul,Law.add,Law.add,Law.const_mul,Law.mul_const,Law.mul_const] at r
  have hs := a.1.1.2.2.2.2.2.2.2.1
  have hp := a.1.1.2.2.2.2.2.2.2.2.1
  have z := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (a.1.2.2.2.2.2.2.2.1 α) (by positivity : 0 ≤ 8*δ^2))
      (mul_le_mul_of_nonneg_right (a.price ι)
        (by unfold wire Probe.wireLoss; positivity : 0 ≤ wire A s)))
    ((a.1.2.2.2.2.2.1 ι).trans (mul_le_mul_of_nonneg_right q (V_pos n).le))
  apply le_of_mul_le_mul_left _ d
  rw [← mul_assoc, mul_comm δ (2:ℝ)]
  have c : |μ.E (fun o => f o * dualError A l ι α h o)| ≤ μ.E (fun o => |dualError A l ι α h o|) :=
    (exp_abs μ _).trans (μ.mono fun o => (abs_mul ..).trans_le
      (mul_le_of_le_one_left (abs_nonneg _) (v o)))
  exact ((mul_le_mul_of_nonneg_left c (by positivity)).trans
    (r.trans z)).trans_eq (by unfold tollFactor; ring)

theorem Accurate.dual_income (a : Accurate A β ρ (δ^2) h l) (d : 0 < δ)
    (q : 4/logSide n ≤ δ^2) (ι α : Fin 3) (z : Vec)
    {f : draw n s m → ℝ} (v : ∀ o, |f o| ≤ 1) :
    let μ := lot n s ρ A.p m
    |(rooted μ).E (fun x => f x.1 * blendAt A l true ι α h z x) -
      μ.E (fun o => f o * dualIncome A l ι α o) / V n| ≤ δ * tollFactor A s β := by
  intro μ
  rw [root_mean]
  simp only [← mul_sum,dual_total a.1.1 ι α a.room,mul_add,mul_left_comm (f _) (2:ℝ),
    Law.add,Law.const_mul]
  rw [← sub_div,add_sub_cancel_left,abs_div,abs_of_pos (V_pos n),abs_mul,abs_of_pos
    (by norm_num : (0:ℝ) < 2),div_le_iff₀ (V_pos n)]
  exact a.dual_rem d q ι α v

def blendIncome (A : Setup) (l : List (Indices 3 n s m)) (c : Bool)
    (ι α : Fin 3) (o : draw n s m) :=
  if c then dualIncome A l ι α o else principal A l ι o

theorem Accurate.blend_income (a : Accurate A β ρ (δ^2) h l) (d : 0 < δ)
    (q : 4/logSide n ≤ δ^2) (c : Bool) (ι α : Fin 3) (z : Vec)
    {f : draw n s m → ℝ} (v : ∀ o, |f o| ≤ 1) :
    let μ := lot n s ρ A.p m
    |(rooted μ).E (fun x => f x.1 * blendAt A l c ι α h z x) -
      μ.E (fun o => f o * blendIncome A l c ι α o) / V n| ≤ δ * tollFactor A s β := by
  cases c
  · intro μ
    rw [root_mean]
    simp only [← mul_sum,principal_total,blendIncome,Bool.false_eq_true,↓reduceIte,
      sub_self,abs_zero]
    exact (abs_nonneg _).trans (a.dual_income d q ι α z v)
  exact a.dual_income d q ι α z v
end Panel
end Gap.Sync

end PD3
