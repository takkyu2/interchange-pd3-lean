module

public import PD3.Sticks

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

variable {w : ℕ → ℝ} {i j k l : ℕ}

theorem key_injective (w : ℕ → ℝ) : Injective (stickKey w) :=
  fun _ _ h => congrArg (fun a : ℝ ×ₗ ℕᵒᵈ => OrderDual.ofDual (ofLex a).2) h

theorem key_le (h : stickKey w i ≤ stickKey w j) : w i ≤ w j :=
  (Prod.Lex.le_iff'.mp h).1

theorem rank_exists (hs : Summable w) (h : 0 < w j) : ∃ i, atRank w i j := by
  have e : {k | ¬ w k < w j}.Finite :=
    eventually_cofinite.mp (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds h))
  have a : {k | stickKey w j < stickKey w k}.Finite :=
    e.subset (fun _ hk => not_lt.mpr (key_le (le_of_lt hk)))
  exact ⟨a.toFinset.card,h,a.toFinset,rfl,fun k => a.mem_toFinset⟩

theorem atRank.single (a : atRank w i j) (b : atRank w k j) : i = k := by
  obtain ⟨_,T,rfl,h⟩ := a
  obtain ⟨_,U,rfl,g⟩ := b
  exact congrArg card (Finset.ext fun x => (h x).trans (g x).symm)

theorem atRank.before (a : atRank w i j) (b : atRank w k l)
    (h : stickKey w l < stickKey w j) : i < k := by
  obtain ⟨_,T,rfl,u⟩ := a
  obtain ⟨_,U,rfl,v⟩ := b
  apply card_lt_card
  exact ⟨fun x hx => (v x).mpr (h.trans ((u x).mp hx)),
    fun ht => (lt_irrefl _) ((u j).mp (ht ((v j).mpr h)))⟩

theorem atRank.unique (a : atRank w i j) (b : atRank w i l) : j = l := by
  rcases lt_trichotomy (stickKey w j) (stickKey w l) with h|h|h
  · exact False.elim ((lt_irrefl i) (b.before a h))
  · exact key_injective w h
  exact False.elim ((lt_irrefl i) (a.before b h))

theorem atRank.previous (a : atRank w (i+1) j) :
    ∃ k, atRank w i k ∧ w j ≤ w k := by
  obtain ⟨p,T,t,h⟩ := a
  obtain ⟨k,hk,e⟩ := T.exists_min_image (stickKey w) (card_pos.mp (by omega))
  have l := (h k).mp hk
  have m := key_le l.le
  refine ⟨k,⟨p.trans_le m,T.erase k,by rw [card_erase_of_mem hk,t,Nat.add_sub_cancel],?_⟩,m⟩
  intro x
  rw [mem_erase]
  exact ⟨fun q => lt_of_le_of_ne (e _ q.2) (fun u => q.1 (key_injective _ u.symm)),
    fun q => ⟨fun he => q.ne (congrArg _ he.symm),(h _).mpr (l.trans q)⟩⟩

theorem atRank.value (a : atRank w i j) : descending w i = w j := by
  rw [descending,tsum_eq_single j,ite_eq_left a]
  exact fun k ne => ite_eq_right (fun b => ne (atRank.unique b a))

theorem descending_absent (a : ¬ ∃ j, atRank w i j) : descending w i = 0 := by
  simp [descending,show ∀ j, ¬ atRank w i j from not_exists.mp a]

theorem descending_nonneg (w : ℕ → ℝ) (i : ℕ) : 0 ≤ descending w i := by
  by_cases a : ∃ j, atRank w i j
  · obtain ⟨j,h⟩ := a
    rw [h.value]
    exact h.1.le
  exact (descending_absent a).ge

theorem descending_anti (w : ℕ → ℝ) : Antitone (descending w) := by
  apply antitone_nat_of_succ_le
  intro i
  by_cases a : ∃ j, atRank w (i+1) j
  · obtain ⟨j,h⟩ := a
    obtain ⟨k,b,e⟩ := h.previous
    rw [b.value,h.value]
    exact e
  rw [descending_absent a]
  exact descending_nonneg ..

/-- Arbitrary zero-preserving statistics can be summed before sorting.
No assumption that all sticks are nonzero is needed. -/
theorem descending_hasSum (hs : Summable w) (hp : ∀ i, 0 ≤ w i) (f : ℝ → ℝ) (h0 : f 0 = 0)
    (a : ℝ) : HasSum (fun i => f (descending w i)) a ↔ HasSum (fun j => f (w j)) a := by
  let Z := Function.support fun j => f (w j)
  have ex (j : Z) : ∃ i, atRank w i j.val := by
    apply rank_exists hs
    apply lt_of_le_of_ne (hp _)
    exact fun e => j.property ((congrArg f e.symm).trans h0)
  choose r hr using ex
  refine hasSum_iff_hasSum_of_ne_zero_bij r ?_ ?_ (fun j => congrArg f (hr j).value)
  · intro j k h
    exact Subtype.ext ((hr j).unique (h.symm ▸ hr k))
  intro i hi
  change f (descending w i) ≠ 0 at hi
  by_cases a : ∃ j, atRank w i j
  · obtain ⟨j,hj⟩ := a
    rw [hj.value] at hi
    exact ⟨⟨j,hi⟩,(hr ⟨j,hi⟩).single hj⟩
  exact False.elim (hi ((congrArg f (descending_absent a)).trans h0))

theorem pd_sum_iff (u : Sticks) (a : ℝ) : HasSum (pd u) a ↔ HasSum (piece u) a :=
  descending_hasSum (stick_summable u) (piece_nonneg u) id rfl a

theorem pd_nonneg (u : Sticks) (i : ℕ) : 0 ≤ pd u i := descending_nonneg ..
theorem pd_anti (u : Sticks) : Antitone (pd u) := descending_anti _
theorem pd_summable (u : Sticks) : Summable (pd u) :=
  ((pd_sum_iff u _).mpr (stick_summable u).hasSum).summable
theorem pd_le (u : Sticks) : ∑' i, pd u i ≤ 1 :=
  ((pd_sum_iff u _).mpr (stick_summable u).hasSum).tsum_eq.le.trans (stick_le u)

theorem pd_unit (u : Sticks) (i : ℕ) : pd u i ≤ 1 :=
  ((pd_summable u).le_tsum i (fun j _ => pd_nonneg u j)).trans (pd_le u)

theorem stickKey_lt {v : ℕ → ℝ} (j k : ℕ) :
    stickKey v j < stickKey v k ↔ v j < v k ∨ v j = v k ∧ k < j :=
  Prod.Lex.lt_iff

theorem rank_event (i j : ℕ) : MeasurableSet {u | atRank (piece u) i j} := by
  have e (k : ℕ) : MeasurableSet {u | stickKey (piece u) j < stickKey (piece u) k} := by
    simp_rw [stickKey_lt]
    exact (measurableSet_lt (measurable_piece j) (measurable_piece k)).union
      ((measurableSet_eq_fun (measurable_piece j) (measurable_piece k)).inter
        (MeasurableSet.const _))
  simp only [atRank,Set.ofPred_and,Set.ofPred_exists,Set.ofPred_forall]
  exact (measurableSet_lt measurable_const (measurable_piece j)).inter
    (MeasurableSet.iUnion fun T => (MeasurableSet.const _).inter
      (MeasurableSet.iInter fun k => (MeasurableSet.const _).iff (e k)))

theorem pd_measurable : Measurable pd := by
  apply Measurable.of_eval
  intro i
  exact Measurable.tsum (f := fun j u => if atRank (piece u) i j then piece u j else 0)
    (fun j => Measurable.ite (rank_event i j) (measurable_piece j) measurable_const)

instance pd_probability : IsProbabilityMeasure PD1 :=
  (Measure.isProbabilityMeasure_map_iff pd_measurable.aemeasurable).mpr inferInstance

end PD3
