module

public import PD3.CutMask

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S : Type*} [DecidableEq S] [Fintype S]
  {π τ : Equiv.Perm S} {P U V : Finset S} {x y : S}

theorem clear_weight (π : Equiv.Perm S) (P : Finset S) (A : Finset S → ℝ) :
    ∑ U : Finset S, (if Published π P U ∧ Clear π (P ∪ U) then A U else 0) =
      A (dead π P) := by
  rw [sum_eq_single (dead π P)]
  · have e := published_all π P
    exact ite_eq_left ⟨e,(all_iff e).mpr rfl⟩
  · intro U _ n
    exact ite_eq_right fun h => n ((all_iff h.1).mp h.2)
  simp

/-- One term for each actual internal cycle. The index is the union of
all *other* cycles, so gates touching just this cycle are not frozen. -/
theorem single_weight (π : Equiv.Perm S) (P : Finset S)
    (A : Finset S → Finset S → ℝ) :
    ∑ U : Finset S, (if Published π P U ∧ Single π (P ∪ U)
      then A U (dead π (P ∪ U)) else 0) =
    ∑ C ∈ internal π P, A (dead π P \ C) C := by
  rw [← sum_filter]
  let f := fun U => dead π P \ U
  refine sum_nbij' f f ?_ ?_ ?_ ?_ ?_
  · intro U h
    obtain ⟨_,a,b⟩ := mem_filter.mp h
    exact (missing_iff a).mp b
  · intro C h
    exact mem_filter.mpr ⟨mem_univ _,publish_except h⟩
  · intro U h
    have a := (mem_filter.mp h).2.1
    exact double_diff (a.1.sub_dead a.2)
  · intro C h
    exact double_diff (internal_iff.mp h).1
  intro U h
  have e := (mem_filter.mp h).2.1
  unfold f
  rw [closed_mask e.1,double_diff (e.1.sub_dead e.2)]

def takeWeight (π : Equiv.Perm S) (P U : Finset S) (a : ℝ) :=
  if Published π P U then a else 0

omit [DecidableEq S] [Fintype S] in
theorem held_weight {G : Type*} [DecidableEq G] [Fintype G]
    (c : Wiring S G) (P U : Finset S) (J : (G → Bool) → ℝ)
    (e : within (exposed c U) J) :
    within (exposed c U) (fun w => takeWeight (c.perm w) P U (J w)) := by
  intro w v
  have r := closed_eq (U := U) (π := c.perm (blend (exposed c U) w v)) (τ := c.perm w)
    (fun _ h => fixed_row c h w v)
  have q : Published (c.perm (blend (exposed c U) w v)) P U ↔ Published (c.perm w) P U :=
    and_congr_left' r
  exact if_congr q (e w v) rfl

section
variable {G : Type*} [DecidableEq G] [Fintype G] (c : Wiring S G) (p : G → Law Bool)
  (P : Finset S) (J : Finset S → (G → Bool) → ℝ)
  (g : Finset S → (G → Bool) → S → S → ℝ)

def gateWeight (U : Finset S) (w : G → Bool) := takeWeight (c.perm w) P U (J U w)

def remaining (U : Finset S) (w : G → Bool) :=
  energy (freeze c (exposed c U) w) p (P ∪ U) (mask U (g U w))

def liveCost (w : G → Bool) :=
  let D := dead (c.perm w) P
  J D w * arcSum (c.perm w) P (g D w)

def oneCost (w : G → Bool) :=
  let π := c.perm w
  let D := dead π P
  ∑ C ∈ internal π P,
    J (D \ C) w * (∑ z ∈ C, g (D \ C) w z (π z)) ^ 2

def reference (w : G → Bool) :=
  let D := dead (c.perm w) P
  J D w * remaining c p P g D w

omit [Fintype G] in
theorem live_sum (w : G → Bool) :
    (∑ U, gateWeight c P J U w * arcPower c (P ∪ U) (mask U (g U w)) w) =
    liveCost c P J g w := by
  refine Eq.trans ?_ (clear_weight (c.perm w) P
    (fun U => J U w * arcSum (c.perm w) P (g U w)))
  refine sum_congr rfl fun U _ => ?_
  by_cases a : Published (c.perm w) P U
  · change _ * (if Clear (c.perm w) (P ∪ U) then
      arcSum (c.perm w) (P ∪ U) (mask U (g U w)) else 0) = _
    simp [gateWeight,takeWeight,a,arm_mask a,mul_ite]
  simp [gateWeight,takeWeight,a]

theorem reference_sum (w : G → Bool) :
    (∑ U, gateWeight c P J U w * ind (Clear (c.perm w) (P ∪ U)) *
      remaining c p P g U w) = reference c p P J g w := by
  refine Eq.trans ?_ (clear_weight (c.perm w) P (fun U => J U w * remaining c p P g U w))
  refine sum_congr rfl fun U _ => ?_
  by_cases a : Published (c.perm w) P U <;> by_cases b : Clear (c.perm w) (P ∪ U) <;>
    simp [a,b,gateWeight,takeWeight]

omit [Fintype G] in
theorem one_sum (w : G → Bool) :
    (∑ U, gateWeight c P J U w * cyclePower c (P ∪ U) (mask U (g U w)) w) =
    oneCost c P J g w := by
  refine Eq.trans ?_ (single_weight (c.perm w) P
    (fun U C => J U w * (∑ z ∈ C, g U w z (c.perm w z)) ^ 2))
  refine sum_congr rfl fun U _ => ?_
  have e : (∑ z ∈ dead (c.perm w) (P ∪ U), row c (mask U (g U w)) w z) =
      ∑ z ∈ dead (c.perm w) (P ∪ U), g U w z (c.perm w z) := by
    refine sum_congr rfl fun z hz => ite_eq_right fun a => ?_
    exact disjoint_left.mp (dead_disjoint _ _) (mem_union_right P a) hz
  by_cases a : Published (c.perm w) P U <;> by_cases b : Single (c.perm w) (P ∪ U) <;>
    simp [gateWeight,takeWeight,cyclePower,a,b,e]

end

end Current

end PD3
