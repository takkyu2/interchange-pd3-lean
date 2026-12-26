module

public import PD3.FrozenIdentity

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S : Type*} [DecidableEq S] [Fintype S]
  {π τ : Equiv.Perm S} {P U V : Finset S} {x y : S}

omit [Fintype S] [DecidableEq S] in
theorem closed_eq (h : ∀ z ∈ U, π z = τ z) : Closed π U ↔ Closed τ U := by
  suffices ∀ {a b : Equiv.Perm S}, (∀ z ∈ U, a z = b z) → Closed a U → Closed b U from
    ⟨this h,this fun z hz => (h z hz).symm⟩
  intro a b e p z
  refine ⟨fun hz => ?_,fun hz => (e z hz) ▸ (p z).mpr hz⟩
  have u := p.inverse (b z) |>.mpr hz
  have v := b.injective ((e _ u).symm.trans (a.apply_symm_apply _))
  exact v ▸ u

theorem closed_mask (h : Closed π U) (P : Finset S) :
    dead π (P ∪ U) = dead π P \ U := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨d,k⟩ := disjoint_union_left.mp (dead_disjoint π (P ∪ U))
    exact mem_sdiff.mpr ⟨(closed_dead π (P ∪ U)).sub_dead d hz,disjoint_right.mp k hz⟩
  apply ((closed_dead π P).sdiff h).sub_dead
  rw [disjoint_union_left]
  exact ⟨disjoint_of_subset_right sdiff_subset (dead_disjoint _ _),
    disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp b).2 a⟩

def Published (π : Equiv.Perm S) (P U : Finset S) :=
  Closed π U ∧ Disjoint P U

theorem published_all (π : Equiv.Perm S) (P : Finset S) :
    Published π P (dead π P) := ⟨closed_dead π P,dead_disjoint ..⟩

theorem all_iff (h : Published π P U) :
    Clear π (P ∪ U) ↔ U = dead π P := by
  have a := h.1.sub_dead h.2
  rw [clear_iff,closed_mask h.1,sdiff_eq_empty_iff_subset]
  exact ⟨fun b => Subset.antisymm a b,fun e => e ▸ Subset.refl _⟩

omit [Fintype S] in
theorem tail_outside (h : Closed π U) {g f : S → ℝ} (e : ∀ z ∉ U, f z = g z)
    {x : S} (a : Live π P x) (k : x ∉ U) :
    tailFlow π (P ∪ U) f x = tailFlow π P g x := by
  have n : π x ∉ U := mt (h x).mp k
  by_cases q : π x ∈ P
  · rw [tail_pin (mem_union_left U q),tail_pin q,e x k]
  have b : Live π (P ∪ U) x := ⟨_,mem_union_left _ a.mem⟩
  rw [tail_next b (by simp [n,q]),tail_next a q,e x k,
    tail_outside h e ((live_forward q).mpr a) n]
termination_by lag π P x
decreasing_by rw [lag_succ a q]; omega

def arcSum (π : Equiv.Perm S) (P : Finset S) (g : S → S → ℝ) :=
  ∑ z ∈ P, tailFlow π P (fun y => g y (π y)) z ^ 2

theorem arm_mask (h : Published π P U) (g : S → S → ℝ) :
    arcSum π (P ∪ U) (mask U g) = arcSum π P g := by
  unfold arcSum
  rw [sum_union h.2]
  have a (z) (hz : z ∈ U) :
      tailFlow π (P ∪ U) (fun y => mask U g y (π y)) z ^ 2 = 0 := by
    rw [tail_pin (mem_union_right P ((h.1 z).mpr hz))]
    simp [mask,hz]
  rw [sum_eq_zero a,add_zero]
  refine sum_congr rfl fun z hz => congrArg (· ^ 2) ?_
  exact tail_outside h.1 (fun v hv => ite_eq_right hv) (pin_live _ hz)
    (disjoint_left.mp h.2 hz)

def Cycle (π : Equiv.Perm S) (C : Finset S) : Prop :=
  Closed π C ∧ C.Nonempty ∧ ∀ U ⊆ C, Closed π U → U.Nonempty → U = C

def internal (π : Equiv.Perm S) (P : Finset S) :=
  (dead π P).powerset.filter (Cycle π)

omit [DecidableEq S] in
theorem internal_iff : U ∈ internal π P ↔ U ⊆ dead π P ∧ Cycle π U := by
  simp only [internal,mem_filter,mem_powerset]

theorem single_iff : Single π P ↔ Cycle π (dead π P) :=
  ⟨fun a => ⟨closed_dead π P,a⟩,And.right⟩

theorem missing_iff (h : Published π P U) :
    Single π (P ∪ U) ↔ dead π P \ U ∈ internal π P := by
  rw [single_iff,closed_mask h.1,internal_iff,and_iff_right sdiff_subset]

omit [Fintype S] in
theorem double_diff (a : U ⊆ V) : V \ (V \ U) = U := by
  ext z
  simp only [Finset.mem_sdiff]
  have b : z ∈ U → z ∈ V := fun h => a h
  tauto

theorem publish_except (h : U ∈ internal π P) :
    Published π P (dead π P \ U) ∧ Single π (P ∪ (dead π P \ U)) := by
  have a := internal_iff.mp h
  have b : Published π P (dead π P \ U) :=
    ⟨(closed_dead π P).sdiff a.2.1,disjoint_of_subset_right sdiff_subset (dead_disjoint _ _)⟩
  refine ⟨b,(missing_iff b).mpr ?_⟩
  rwa [double_diff a.1]

end Current

end PD3
