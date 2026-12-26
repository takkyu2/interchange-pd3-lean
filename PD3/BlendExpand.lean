module

public import PD3.BlendLinear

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

open Canopy Marks
variable {Q q e : ℕ} {K : ℝ}

def slantDensity (A : Setup) (o : draw n s m) :=
  referenceMean (table n s m) slant A.p o / V n

def slantIncome (A : Setup) (l : List (Indices 3 n s m)) (o : draw n s m) :=
  if Pool.usable A l o then referenceMean (table n s m) slant A.p o else 0

theorem slant_formula (v : Ready A l) (o : draw n s m) :
    slantIncome A l o =
      blendIncome A l true 0 0 o + blendIncome A l true 1 1 o +
      blendIncome A l true 0 1 o + blendIncome A l true 1 0 o -
      blendIncome A l false 0 1 o - blendIncome A l false 1 0 o := by
  by_cases w : Pool.usable A l o
  · have y : (sample A o).P = face (table n s m).circuit.first o.1 :=
      congrArg (face _) (Harmonic.sites_base (Harmonic.many_pins w.1) A.p)
    simp only [slantIncome,blendIncome,dualIncome,principal,ite_eq_left w,
      Bool.false_eq_true,↓reduceIte]
    have r := expanded (sample A o) (direction 0) (direction 1) (sample_thin v w).active separate
    dsimp only at r
    rw [y] at r
    exact r
  simp [slantIncome,blendIncome,dualIncome,principal,w]

theorem slant_cost (v : Ready A l) (w : Pool.usable A l o) :
    slantIncome A l o ≤ (income A l 0 o + income A l 1 o)*2 := by
  have y : (sample A o).P = face (table n s m).circuit.first o.1 :=
    congrArg (face _) (Harmonic.sites_base (Harmonic.many_pins w.1) A.p)
  simp only [slantIncome,income,ite_eq_left w]
  rw [mul_comm]
  have r := ref_add_le (sample A o) (direction 0) (direction 1) (sample_thin v w).active
  rw [y] at r
  exact r

theorem slant_outside (v : Funded A β ρ l)
    (e : missed A.B A.r n * (stormCost s A.p * V n^7) ≤ 1) :
    (lot n s ρ A.p m).E (referenceMean (table n s m) slant A.p) ≤
      (lot n s ρ A.p m).E (slantIncome A l) + 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,hp,hf,hq,_⟩ := v.1
  have i := storm_moment (ρ*V n) hq hp v.2.1 hf (f := slant) slant_bound v.2.2.1
  rw [vol_eq] at i
  exact outside_cost _ (fun o => by unfold slantIncome; split; exact reference_nn o; exact le_rfl)
    (fun o _ h => (show referenceMean _ slant A.p o = slantIncome A l o from
      (ite_eq_left h).symm).le) v.2.2.2.1 i e

theorem slant_product (v : Funded A β ρ l)
    (e : missed A.B A.r n * (stormCost s A.p * V n^7) ≤ 1)
    {f : draw n s m → ℝ} (u : ∀ o, |f o| ≤ 1)
    (h : ∀ (c : Bool) (ι α : Fin 3),
      |(lot n s ρ A.p m).E (fun o => f o * blendIncome A l c ι α o) / V n| ≤ δ) :
    |(lot n s ρ A.p m).E (fun o => f o * slantDensity A o)| ≤ 6*δ + 1/V n := by
  let μ := lot n s ρ A.p m
  let F := referenceMean (table n s m) slant A.p
  let Y := μ.E (fun o => f o * slantIncome A l o)
  have a : |Y / V n| ≤ 6*δ := by
    simp only [Y,slant_formula v.1,mul_sub,mul_add,Law.sub,Law.add,sub_div,add_div]
    exact abs_le.mpr (by
      have p c i j := abs_le.mp (h c i j)
      unfold μ
      constructor <;> linarith only [p true 0 0,p true 1 1,p true 0 1,p true 1 0,
        p false 0 1,p false 1 0])
  have b : |μ.E (fun o => f o * F o) - Y| ≤ 1 := by
    unfold Y
    rw [← Law.sub]
    apply (exp_abs _ _).trans
    refine (μ.mono (g := fun o => F o - slantIncome A l o) fun o => ?_).trans ?_
    · have r : 0 ≤ F o - slantIncome A l o := sub_nonneg.mpr (by
        unfold slantIncome; split; exact le_rfl; exact reference_nn o)
      rw [← mul_sub,abs_mul,abs_of_nonneg r]
      exact mul_le_of_le_one_left r (u o)
    rw [Law.sub,sub_le_iff_le_add']
    exact slant_outside v e
  have w : μ.E (fun o => f o * slantDensity A o) = μ.E (fun o => f o * F o) / V n := by
    simp only [slantDensity,F,div_eq_mul_inv,← mul_assoc,Law.mul_const]
  rw [w,show μ.E (fun o => f o * F o) = Y + (μ.E (fun o => f o * F o)-Y) by ring,add_div]
  refine (abs_add_le ..).trans (add_le_add a ?_)
  rw [abs_div,abs_of_pos (V_pos n)]
  exact div_le_div_of_nonneg_right b (V_pos n).le

end Panel
end Gap.Sync

end PD3
