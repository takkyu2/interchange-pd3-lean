module

public import PD3.GridMix
public import PD3.Parts
public import PD3.BlockMass
public import PD3.WindingScatter

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]
  {π τ : Equiv.Perm X} {x : I → X} {σ : Equiv.Perm I} {i j : I} {r k l : ℕ}
open Ewens
variable {u v : X}

omit [DecidableEq X] in
theorem class_mem (π : Equiv.Perm X) (u v : X) :
    v ∈ orbitIn univ π u ↔ Same π u v := by
  rw [orbitIn,mem_filter,and_iff_right (mem_univ _)]
  rfl

omit [DecidableEq X] in
theorem carried (π : Equiv.Perm X) (u v : X) :
    Same π u (π v) ↔ Same π u v := by
  rw [connected,connected,Equiv.Perm.sameCycle_apply_right]

theorem holds (π : Equiv.Perm X) (a : Injective x) (i j : I) :
    j ∈ orbitIn univ (order π x) i ↔ Same π (x i) (x j) :=
  (class_mem ..).trans ((order_next π a).reach a i j).symm

theorem assembles (π : Equiv.Perm X) (a : Injective x) (i : I) :
    (orbitIn univ (order π x) i).biUnion (fun j => inputs π (pins x) (x j)) =
      orbitIn univ π (x i) := by
  ext z
  rw [mem_biUnion,class_mem]
  constructor
  · rintro ⟨j,h,f⟩
    obtain ⟨k,_,rfl⟩ := mem_image.mp f
    obtain ⟨t,u⟩ := (holds π a i j).mp h
    exact ⟨k+t,by rw [iterate_add_apply,u]⟩
  intro h
  have y : z ∈ Parts.space π (pins x) := by
    obtain ⟨k,rfl⟩ := h
    exact Parts.travel (Parts.mem_space.mpr (pin_live π (pinned x i))) k
  obtain ⟨v,hv,g⟩ := Parts.owner y
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  refine ⟨j,(holds π a i j).mpr ?_,g⟩
  obtain ⟨k,_,rfl⟩ := mem_image.mp g
  have t : Same π (x j) (π^[k] (x j)) := ⟨k,rfl⟩
  exact connected.mpr ((connected.mp h).trans (connected.mp t).symm)

theorem receipt_cycle (π : Equiv.Perm X) (a : Injective x) (i : I) (g : X → X → ℝ) :
    ∑ j ∈ orbitIn univ (order π x) i, receipt π x g j =
      ∑ z ∈ orbitIn univ π (x i), flow π g z := by
  let σ := order π x
  let S := orbitIn univ σ i
  have h (j : I) : σ j ∈ S ↔ j ∈ S := by
    unfold S; rw [class_mem,class_mem,carried]
  have d : Set.PairwiseDisjoint (↑S : Set I) (fun j => inputs π (pins x) (x j)) :=
    fun j _ k _ ne => Parts.separated (pinned x j) (pinned x k) (a.ne ne)
  rw [← assembles π a i,sum_biUnion d]
  symm
  refine sum_bij (fun j _ => σ j) (fun j v => (h j).mpr v)
    (fun _ _ _ _ e => σ.injective e) ?_ ?_
  · intro j u
    exact ⟨σ.symm j,(h _).mp (by rwa [Equiv.apply_symm_apply]),Equiv.apply_symm_apply ..⟩
  intro j _
  rw [receipt,show σ = order π x from rfl,Equiv.symm_apply_apply,
    inputs,sum_image (Parts.injective (pinned x j))]
  rfl

variable {s : ℝ} {n : ℕ} {ω : Ω} {y : I → Point 3 n}

def tally (s : ℝ) (n : ℕ) (ω : Ω) (y : I → Point 3 n) (C : Finset Loc) :=
  univ.filter fun i => classAt s n ω (y i) = C

def cycleEnd (s : ℝ) (n : ℕ) (ω : Ω) (C : Finset Loc) :=
  (D s n ω C 0:ℝ) / Real.sqrt (V n)

theorem tally_eq (a : Injective y) (i : I) :
    tally s n ω y (classAt s n ω (y i)) =
      orbitIn univ (order (physical s n ω) y) i := by
  ext j
  rw [tally,mem_filter,and_iff_right (mem_univ _),holds _ a,← class_eq]

theorem cycleEnd_sq (s : ℝ) (n : ℕ) (ω : Ω) (C : Finset Loc) :
    cycleEnd s n ω C ^ 2 = energy s n ω C := by
  rw [cycleEnd,div_pow,Real.sq_sqrt (V_pos n).le,energy]

theorem entry_total (a : Injective y) (i : I) :
    ∑ j ∈ tally s n ω y (classAt s n ω (y i)), entries s n ω y j =
      cycleEnd s n ω (classAt s n ω (y i)) := by
  rw [tally_eq a]
  simp only [entries]
  rw [receipt_cycle _ a,cycleEnd,D,classAt,← MeshLift.physical_orbit,
    sum_image Subtype.val_injective.injOn,Finset.sum_apply 0,Int.cast_sum,sum_div]
  rfl

theorem entry_length (a : Injective y) (i : I) :
    ∑ j ∈ tally s n ω y (classAt s n ω (y i)), receipt (physical s n ω) y (mass n) j =
      (classAt s n ω (y i)).card / V n := by
  rw [tally_eq a,receipt_cycle _ a,classAt,← MeshLift.physical_orbit,
    card_image_of_injective _ Subtype.val_injective]
  simp [flow,mass,div_eq_mul_inv]

theorem roster_iff (d : ¬defect (physical s n ω) y r) (i : I) :
    i ∈ roster (physical s n ω) y r ↔ r < (classAt s n ω (y i)).card := by
  rw [classAt,← long_iff (box_inj ..) (box_mem s n ω) (y i).property,← Pulse.long_physical]
  refine ⟨long_label,fun h => ?_⟩
  by_contra f
  have a := (stable_roster d).1
  apply h (lag (physical s n ω) (pins y) (y i)) (lt_of_not_ge (mt mem_roster.mpr f))
  exact (order_next (physical s n ω) a.1 i).trans (congrArg y (a.2 i f))

end Marks

end PD3
