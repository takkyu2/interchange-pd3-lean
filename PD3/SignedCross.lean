module

public import PD3.ExposeTrace

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}

variable {g : S → S → ℝ} {J : Finset S → (G → Bool) → ℝ}

def totalFlow (c : Wiring S G) (g : S → S → ℝ) (U : Finset S) (w : G → Bool) :=
  ∑ z ∈ U, row c g w z

def deadFlow (c : Wiring S G) (P : Finset S) (g : S → S → ℝ) (w : G → Bool) :=
  totalFlow c g (dead (c.perm w) P) w

omit [DecidableEq S] [Fintype S] in
theorem held_flow (c : Wiring S G) (g : S → S → ℝ) (U : Finset S) :
    within (exposed c U) (totalFlow c g U) := by
  intro w v
  exact sum_congr rfl fun z hz => congrArg (g z) (fixed_row c hz w v)

omit [Fintype G] in
theorem flow_split (c : Wiring S G) (g : S → S → ℝ) (w : G → Bool)
    {C : Finset S} (h : C ∈ internal (c.perm w) P) :
    totalFlow c g (dead (c.perm w) P \ C) w = deadFlow c P g w - totalFlow c g C w :=
  eq_sub_iff_add_eq.mpr (sum_sdiff ((internal_iff.mp h).1))

/-- Signed cross-current identity. The test on the right can see all the other cycles
but cannot inspect the gate settings of the returned cycle alone. -/
theorem cross_identity (a : Conserved c g) (e : ∀ U, within (exposed c U) (J U))
    (ok : ∀ U w, Published (c.perm w) P U → J U w ≠ 0 →
      Grounded (freeze c (exposed c U) w) p (P ∪ U)) :
    (joint p).E (fun w => J (dead (c.perm w) P) w * deadFlow c P g w *
      residualTrace c p P g (dead (c.perm w) P) w) =
    (joint p).E (fun w => ∑ C ∈ internal (c.perm w) P,
      J (dead (c.perm w) P \ C) w * (deadFlow c P g w - totalFlow c g C w) * totalFlow c g C w) := by
  let F := fun U w => J U w * totalFlow c g U w
  have f (U) : within (exposed c U) (F U) := by
    intro w v
    exact congrArg₂ (· * ·) (e U w v) (held_flow c g U w v)
  have t := exposure_linear a f (p := p) (P := P)
    (fun U w h k => ok U w h (fun z => k (by simp [F,z])))
  refine t.symm.trans ((joint p).congr fun w => sum_congr rfl fun C h => ?_)
  unfold F
  rw [flow_split c g w h]
  rfl



variable {C D : Finset S}

omit [Fintype S] in
theorem Cycle.le_of_mem (h : Cycle π C) (b : Closed π D) (x : z ∈ C) (u : z ∈ D) :
    C ⊆ D := by
  by_contra e
  obtain ⟨y,hy,v⟩ := not_subset.mp e
  have eq := h.2.2 _ sdiff_subset (h.1.sdiff b) ⟨y,mem_sdiff.mpr ⟨hy,v⟩⟩
  exact (mem_sdiff.mp (eq.symm ▸ x : z ∈ C \ D)).2 u

theorem one_cycle (h : z ∈ dead π P) : ∃! C, C ∈ internal π P ∧ z ∈ C := by
  let U := dead π P \ dead π (insert z P)
  have b : Closed π U := (closed_dead _ _).sdiff (closed_dead _ _)
  have a : z ∈ U := mem_sdiff.mpr ⟨h,disjoint_left.mp (dead_disjoint ..) (mem_insert_self ..)⟩
  have d (V : Finset S) (q : V ⊆ U) (f : Closed π V) (n : V.Nonempty) : z ∈ V := by
    by_contra e
    have g := f.sub_dead (disjoint_insert_left.mpr ⟨e,disjoint_of_subset_right
      (q.trans sdiff_subset) (dead_disjoint π P)⟩)
    obtain ⟨y,hy⟩ := n
    exact (mem_sdiff.mp (q hy)).2 (g hy)
  have u : Cycle π U := by
    refine ⟨b,⟨z,a⟩,fun V q f n => Subset.antisymm q ?_⟩
    intro y hy
    by_contra g
    exact (mem_sdiff.mp (d _ sdiff_subset (b.sdiff f) ⟨y,mem_sdiff.mpr ⟨hy,g⟩⟩)).2
      (d _ q f n)
  refine ⟨U,⟨internal_iff.mpr ⟨sdiff_subset,u⟩,a⟩,fun V ⟨v,w⟩ => ?_⟩
  have k := (internal_iff.mp v).2
  exact Subset.antisymm (k.le_of_mem b w a) (u.le_of_mem k.1 a w)

theorem internal_sum (π : Equiv.Perm S) (P : Finset S) (f : S → ℝ) :
    (∑ C ∈ internal π P, ∑ z ∈ C, f z) = ∑ z ∈ dead π P, f z := by
  have r : (internal π P).biUnion id = dead π P := by
    ext z
    rw [mem_biUnion]
    exact ⟨fun ⟨_,u,v⟩ => (internal_iff.mp u).1 v,fun hz => (one_cycle hz).exists⟩
  have t : (internal π P : Set (Finset S)).PairwiseDisjoint id := by
    intro C hc D hd n
    exact disjoint_left.mpr fun z a b =>
      n ((one_cycle ((internal_iff.mp hc).1 a)).unique ⟨hc,a⟩ ⟨hd,b⟩)
  conv_rhs => rw [← r,sum_biUnion t]
  rfl


end Current

end PD3
