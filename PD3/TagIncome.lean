module

public import PD3.TagTest

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 1024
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

theorem Accurate.rem_tag (a : Accurate A β ρ (δ^2) h l) (d : 0 < δ)
    (q : 4/logSide n ≤ δ^2) (α : Fin 3)
    {f : draw n s m → ℝ} (v : ∀ o, |f o| ≤ 1) :
    2 * |(lot n s ρ A.p m).E (fun o => f o * smoothError A l α h o)| ≤ δ * tollFactor A s β * V n := by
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
  have c : |μ.E (fun o => f o * smoothError A l α h o)| ≤ μ.E (fun o => |smoothError A l α h o|) :=
    (exp_abs μ _).trans (μ.mono fun o => (abs_mul ..).trans_le
      (mul_le_of_le_one_left (abs_nonneg _) (v o)))
  exact ((mul_le_mul_of_nonneg_left c (by positivity)).trans
    (r.trans z)).trans_eq (by unfold tollFactor; ring)

theorem Accurate.tag_income (a : Accurate A β ρ (δ^2) h l) (d : 0 < δ)
    (q : 4/logSide n ≤ δ^2) (α : Fin 3) (z : Vec)
    {f : draw n s m → ℝ} (v : ∀ o, |f o| ≤ 1) :
    let μ := lot n s ρ A.p m
    |(rooted μ).E (fun x => f x.1 * smoothed A l α h z x) -
      μ.E (fun o => f o * income A l α o) / V n| ≤ δ * tollFactor A s β := by
  intro μ
  rw [root_mean]
  simp only [← mul_sum,smoothed_total a.1.1 α a.room,mul_add,mul_left_comm (f _) (2:ℝ),
    Law.add,Law.const_mul]
  unfold income
  rw [← sub_div,add_sub_cancel_left,abs_div,abs_of_pos (V_pos n),abs_mul,abs_of_pos
    (by norm_num : (0:ℝ) < 2),div_le_iff₀ (V_pos n)]
  exact a.rem_tag d q α v

def refDensity (A : Setup) (α : Fin 3) (o : draw n s m) :=
  referenceMean (table n s m) (direction α) A.p o / V n

theorem reference_gap_tag (a : Funded A β ρ l)
    (e : missed A.B A.r n * (stormCost s A.p * V n^7) ≤ 1)
    {f : draw n s m → ℝ} (v : ∀ o, |f o| ≤ 1) :
    let μ := lot n s ρ A.p m
    |μ.E (fun o => f o * income A l 0 o) / V n -
        μ.E (fun o => f o * refDensity A 0 o)| ≤ 1 / V n := by
  intro μ
  let g := referenceMean (table n s m) (direction 0) A.p
  have eq : μ.E (fun o => f o * refDensity A 0 o) = μ.E (fun o => f o * g o) / V n := by
    simp only [refDensity,g,div_eq_mul_inv,← mul_assoc,Law.mul_const]
  have y := income_gap a e
  change |μ.E (income A l 0) / V n - μ.E g / V n| ≤ _ at y
  rw [eq]
  apply le_trans _ y
  rw [← sub_div,← sub_div,abs_div,abs_div,← Law.sub,← Law.sub]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  have r (o) : income A l 0 o ≤ g o := by
    unfold income
    split
    · exact le_rfl
    exact reference_nn o
  refine (exp_abs _ _).trans (le_trans ?_ (neg_le_abs _))
  rw [← Law.neg]
  refine μ.mono fun o => ?_
  rw [← mul_sub,abs_mul,abs_of_nonpos (sub_nonpos.mpr (r o))]
  exact mul_le_of_le_one_left (neg_nonneg.mpr (sub_nonpos.mpr (r o))) (v o)

def label (f : draw n s m → ℝ) : Both n n s m → ℝ :=
  Sum.elim (fun x => f x.1) (fun x => f x.1)

theorem label_invariant (f : draw n s m → ℝ) : Invariant walk (label f) := by
  rintro z (x|x) <;> rfl

theorem label_small {f : draw n s m → ℝ} (v : ∀ o, |f o| ≤ 1) :
    ∀ y, |label f y| ≤ 1 := by
  rintro (x|x) <;> exact v _

theorem label_zero {f : draw n s m → ℝ} (z : (lot n s ρ p m).E f = 0) :
    (pooled n n s ρ ρ p m).E (label f) = 0 := by
  simp only [pooled,half_E,label,Sum.elim_inl,Sum.elim_inr,rooted,Law.pair_E,Law.const,z,
    add_zero,zero_div]

end Panel
end Gap.Sync

end PD3
