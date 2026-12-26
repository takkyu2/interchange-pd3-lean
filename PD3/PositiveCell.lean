module

public import PD3.Grounded

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)
variable {c p} {P : Finset S}

theorem positive_setting (p : G → Law Bool) : ∃ w, 0 < (joint p).mass w := by
  by_contra! h
  have e : (∑ w, (joint p).mass w) = 0 := sum_eq_zero fun w _ =>
    (h w).antisymm ((joint p).nonneg w)
  exact one_ne_zero ((joint p).norm.symm.trans e)

theorem update_pos {w v : G → Bool} (hw : 0 < (joint p).mass w) (hv : 0 < (joint p).mass v)
    (k : G) : 0 < (joint p).mass (update w k (v k)) := by
  have a : 0 < (p k).mass (v k) := by
    refine ((p k).nonneg _).lt_of_ne ?_
    intro e
    have b := (show (joint p).mass v = 0 by
      rw [joint]; exact prod_eq_zero (mem_univ k) e.symm)
    exact hv.ne' b
  have b := mul_pos hw a
  rw [joint_balance] at b
  exact pos_of_mul_pos_left b ((p k).nonneg _)

omit [DecidableEq S] [Fintype S] in
theorem output_eq (c : Wiring S G) (z : S) (v w : G → Bool)
    (h : ∀ i, c.query z = some i → v i = w i) :
    c.perm v z = c.perm w z := by
  let F := fun u : G → Bool => c.perm (fun i => if c.query z = some i then v i else u i) z
  have e (i) : Ignores i F := by
    intro u b
    by_cases k : c.query z = some i
    · unfold F
      congr 2
      funext j
      by_cases q : j = i
      · simp [q,k]
      rw [update_of_ne q]
    have r : (fun j => if c.query z = some j then v j else update u i b j) =
        update (fun j => if c.query z = some j then v j else u j) i b := by
      funext j
      by_cases q : j = i
      · simp [q,k]
      rw [update_of_ne q,update_of_ne q]
    unfold F
    rw [r,c.local_change _ _ _ _ k]
  have a := ignores_all e v w
  have b (i) : (if c.query z = some i then v i else w i) = w i := by
    split
    · exact h i ‹_›
    rfl
  simp only [F,ite_self,b] at a
  exact a

theorem minimal_closed {w v : G → Bool} (u : 0 < (joint p).mass w)
    (v' : 0 < (joint p).mass v)
    (m : ∀ z, 0 < (joint p).mass z →
      (dead (c.perm w) P).card ≤ (dead (c.perm z) P).card) :
    Closed (c.perm v) (dead (c.perm w) P) := by
  let D := dead (c.perm w) P
  have step (i : G) : Closed (c.perm (update w i (v i))) D := by
    let r := update w i (v i)
    rcases single_update c w i (v i) with a|⟨x,y,_,a⟩
    · rw [← a]
      exact closed_dead _ _
    apply transfer_closed a (closed_dead _ _)
    by_contra e
    have b := crossing a (closed_dead _ _) (closed_dead (c.perm r) P) e
    have l := (transfer_closed a.symm (closed_dead (c.perm r) P) b).sub_dead
      (dead_disjoint (c.perm r) P)
    have g := eq_of_subset_of_card_le l (m r (update_pos u v' i))
    rw [g] at b
    exact e b
  intro z
  cases e : c.query z with
  | none =>
    rw [output_eq c z v w (by simp [e])]
    exact dead_closed ..
  | some i =>
    rw [output_eq c z v (update w i (v i)) (by intro j h; simp_all)]
    exact step i z

theorem Grounded.exists_clear (h : Grounded c p P) :
    ∃ w, 0 < (joint p).mass w ∧ Clear (c.perm w) P := by
  let U := univ.filter (fun w => 0 < (joint p).mass w)
  obtain ⟨v,hv⟩ := positive_setting p
  obtain ⟨w,hw,m⟩ := exists_min_image U (fun w => (dead (c.perm w) P).card)
    ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have a := (mem_filter.mp hw).2
  exact ⟨w,a,clear_iff.mpr (h _ (dead_disjoint _ _) fun z b =>
    minimal_closed a b (fun y k => m y (mem_filter.mpr ⟨mem_univ _,k⟩)))⟩

theorem Grounded.prob_pos (h : Grounded c p P) : 0 < clearProb c p P := by
  obtain ⟨w,a,b⟩ := h.exists_clear
  exact sum_pos' (fun v _ => mul_nonneg ((joint p).nonneg v) (ind_mem _).1)
    ⟨w,mem_univ _,by simpa [b] using a⟩

end Current

end PD3
