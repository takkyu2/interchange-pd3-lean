module

public import PD3.ExitEquation

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}

omit [DecidableEq S] [Fintype S] in
theorem Clear.enlarge (a : Clear π P) (e : P ⊆ Q) : Clear π Q := by
  intro x
  obtain ⟨k,h⟩ := a x
  exact ⟨k,e h⟩

omit [DecidableEq S] [Fintype S] in
theorem Grounded.enlarge (a : Grounded c p P) (e : P ⊆ Q) : Grounded c p Q :=
  fun U h => a U (disjoint_of_subset_left e h)

theorem insert_clear :
    Clear π (insert z P) ↔ Clear π P ∨ Single π P ∧ z ∈ dead π P := by
  have l : dead π (insert z P) ⊆ dead π P :=
    (closed_dead _ _).sub_dead (disjoint_of_subset_left (subset_insert z P) (dead_disjoint ..))
  constructor
  · intro h
    by_cases b : Clear π P
    · exact Or.inl b
    have f (U : Finset S) (u : U ⊆ dead π P) (a : Closed π U) (n : U.Nonempty) : z ∈ U := by
      by_contra e
      exact n.ne_empty (h.no_closed a (disjoint_insert_left.mpr
        ⟨e,disjoint_of_subset_right u (dead_disjoint ..)⟩))
    have k := dead_nonempty b
    refine Or.inr ⟨⟨k,fun U u a n => ?_⟩,f _ (Subset.refl _) (closed_dead _ _) k⟩
    refine Subset.antisymm u fun x hx => ?_
    by_contra e
    exact (mem_sdiff.mp (f _ sdiff_subset ((closed_dead _ _).sdiff a)
      ⟨x,mem_sdiff.mpr ⟨hx,e⟩⟩)).2 (f _ u a n)
  rintro (h|⟨b,h⟩)
  · exact h.enlarge (subset_insert ..)
  by_contra e
  have k := b.2 _ l (closed_dead _ _) (dead_nonempty e)
  exact disjoint_left.mp (dead_disjoint π (insert z P)) (mem_insert_self ..) (k.symm ▸ h)

theorem self_return (hz : z ∉ P) :
    Route.exit π (insert z P) z = some z ↔ z ∈ dead π P := by
  have a := pin_live π (mem_insert_self z P)
  rw [Route.exit,ite_eq_left a,Option.some.injEq,mem_dead]
  constructor
  · intro b e
    have u := lag_le (P := insert z P) (mem_insert_of_mem e.mem)
    have d : lag π (insert z P) z ≠ lag π P z := by
      intro h
      rw [h] at b
      exact hz (b ▸ e.mem)
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (lt_of_le_of_ne u d))
    have v := e.mem
    rw [hk,add_comm,iterate_add_apply,iterate_succ_apply',b] at v
    have := lag_le v
    omega
  intro b
  exact (mem_insert.mp a.mem).resolve_right fun e => b ⟨_,e⟩

theorem clear_change (hz : z ∉ P) :
    ind (Clear π (insert z P)) - ind (Clear π P) =
      ind (Single π P ∧ z ∈ dead π P) ∧
    ind (Clear π (insert z P)) * ind (Route.exit π (insert z P) z = some z) =
      ind (Single π P ∧ z ∈ dead π P) := by
  simp only [insert_clear,self_return hz]
  by_cases a : Clear π P
  · simp [a,clear_iff.mp a]
  by_cases b : z ∈ dead π P <;> simp [a,b]



def alone (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (z : S) :=
  (joint p).prob (fun w => Single (c.perm w) P ∧ z ∈ dead (c.perm w) P)

theorem alone_diff (c : Wiring S G) (p : G → Law Bool) (hz : z ∉ P) :
    clearProb c p (insert z P) - clearProb c p P = alone c p P z := by
  unfold clearProb alone Law.prob
  rw [← Law.sub]
  exact (joint p).congr_on fun _ _ => (clear_change hz).1

theorem first_return (h : Grounded c p P) (hz : z ∉ P) :
    clearProb c p (insert z P) * transition c p (hit c p (insert z P) z) z =
      alone c p P z := by
  have u := (h.enlarge (subset_insert z P)).prob_pos.ne'
  rw [hit,← exit_colour,mul_div_cancel₀ _ u]
  exact (joint p).congr_on fun _ _ => (clear_change hz).2


end Current

end PD3
