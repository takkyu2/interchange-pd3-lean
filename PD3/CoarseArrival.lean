module

public import PD3.CoarseTip

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

theorem arrival_none : arrival σ B i = none ↔ i ∈ dead σ B := by
  by_cases h : i ∈ B
  · simp [arrival,h,mem_dead,pin_live σ h]
  rw [arrival,ite_eq_right h,exit_none,mem_dead]

theorem missing (h : B ⊆ S) (u : i ∈ S) (a : i ∉ B) :
    (shuffle S).prob (fun σ => arrival σ B i = none) = 1/((B.card:ℝ)+1) := by
  have z := single_tip (insert_subset u h) (mem_insert_self i B) (mem_insert_self i B)
  have k (σ : Perm I) : arrival σ B i = none ↔ tip σ (insert i B) i = i := by
    rw [arrival_none,← self_return a,exit_tip (pin_live _ (mem_insert_self ..)),Option.some.injEq]
  simp only [k]
  rwa [card_insert_of_notMem a,Nat.cast_add,Nat.cast_one] at z

theorem stable_arrival (l : π.support ≤ S \ B) (σ : Perm I) (i : I) :
    arrival (π*σ*π⁻¹) B (π i) = arrival σ B i := by
  let ρ := π*σ*π⁻¹
  have r (i) (h : i ∈ B) : π i = i :=
    Perm.notMem_support.mp (fun v => (mem_sdiff.mp (l v)).2 h)
  have k (i) : π i ∈ B ↔ i ∈ B := by
    refine ⟨fun h => ?_,fun h => by rwa [r _ h]⟩
    exact π.injective (r _ h) ▸ h
  have z : Semiconj π σ ρ := by intro i; simp [ρ]
  by_cases h : i ∈ B
  · rw [arrival,ite_eq_left ((k i).mpr h),r _ h,arrival,ite_eq_left h]
  have t (n) : ρ^[n] (ρ (π i)) ∈ B ↔ σ^[n] (σ i) ∈ B := by
    rw [← z.eq,← (z.iterate_right n).eq,k]
  have a : Live ρ B (π i) ↔ Live σ B i := exists_congr t
  change arrival ρ B (π i) = _
  rw [arrival,ite_eq_right (mt (k i).mp h),arrival,ite_eq_right h]
  by_cases y : Live σ B i
  · have e : lag ρ B (π i) = lag σ B i :=
      le_antisymm (lag_le ((t _).mpr y.mem)) (lag_le ((t _).mp (a.mpr y).mem))
    rw [exit_tip (a.mpr y),exit_tip y,Current.tip,e,← z.eq,← (z.iterate_right _).eq,r _ y.mem]
    rfl
  rw [exit_none.mpr (mt a.mp y),exit_none.mpr y]

theorem landing (e : B ⊆ U) (a : i ∈ U) (b : i ∉ B)
    (v : tip σ U i ∈ B) : arrival σ B i = some (tip σ U i) := by
  rw [arrival,ite_eq_right b,first_arrival (pin_live σ a) e,arrival,ite_eq_left v]

theorem two_exits (e : i ∉ B) (f : j ∉ B) (d : i ≠ j) (σ : Perm I) :
    let U := insert i (insert j B)
    let x := tip σ U i
    let y := tip σ U j
    (arrival σ B i = arrival σ B j → x = i ∨ x = j ∨ y = i ∨ y = j) ∧
      (arrival σ B i = none → arrival σ B j = none →
        x = i ∧ y = j ∨ x = j ∧ y = i) := by
  intro U x y
  have h : B ⊆ U := fun _ a => mem_insert_of_mem (mem_insert_of_mem a)
  have a : i ∈ U := mem_insert_self ..
  have b : j ∈ U := mem_insert_of_mem (mem_insert_self ..)
  have t : x ≠ y := fun u => d (tip_inj a b u)
  have p : x = i ∨ x = j ∨ arrival σ B i = some x :=
    (mem_insert.mp (tip_pin (pin_live σ a))).imp_right fun z =>
      (mem_insert.mp z).imp_right (landing h a e)
  have q : y = i ∨ y = j ∨ arrival σ B j = some y :=
    (mem_insert.mp (tip_pin (pin_live σ b))).imp_right fun z =>
      (mem_insert.mp z).imp_right (landing h b f)
  constructor <;> grind

theorem double_miss (e : i ∉ B) (f : j ∉ B) (d : i ≠ j) (σ : Perm I) :
    let U := insert i (insert j B)
    ind (arrival σ B i = none) * ind (arrival σ B j = none) ≤
      duo U i j i j σ + duo U i j j i σ := by
  intro U
  have v (x y : I) : 0 ≤ duo U i j x y σ := mul_nonneg (ind_mem _).1 (ind_mem _).1
  have r := add_nonneg (v i j) (v j i)
  by_cases a : arrival σ B i = none
  · rw [ind_true a,one_mul]
    by_cases b : arrival σ B j = none
    · rw [ind_true b]
      rcases (two_exits e f d σ).2 a b with ⟨p,q⟩ | ⟨p,q⟩
      · refine le_trans ?_ (le_add_of_nonneg_right (v j i))
        unfold U duo
        rw [ind_true p,ind_true q,one_mul]
      refine le_trans ?_ (le_add_of_nonneg_left (v i j))
      unfold U duo
      rw [ind_true p,ind_true q,one_mul]
    rwa [ind_false b]
  rwa [ind_false a,zero_mul]

end Coarse
end Marks

end PD3
