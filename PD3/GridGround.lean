module

public import PD3.SpatialPin

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}
namespace PeriodFlow

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (w : I → Bool)
  {U : Finset (I × X)} {P : Finset X} {x : X}


open Toth34.Grid

variable {d N : ℕ} {G : Ground X}

omit [DecidableEq X] in
theorem chart_constant (Z : Chart d N G) (A : X → Prop)
    (h : ∀ e ∈ G.edges, A e.x ↔ A e.y) (x y : X) : A x ↔ A y := by
  have g : Gradient (fun _ => True) (fun u => ind (A (Z.proj u))) 0 := by
    intro u i _ _
    obtain ⟨e,b,a,t⟩ := Z.edge u i
    have q := h e b
    rw [a,t] at q
    simp [q]
  have t := g.rect le_rfl ((Z.height x).symm.tri (Z.height y)) (fun _ _ => trivial)
  by_cases a : A x <;> by_cases b : A y <;> simp [Z.repr,a,b] at t ⊢ <;> norm_num at t

theorem chart_grounded (Z : Chart d N G)
    (covers : ∀ e ∈ G.edges, ∃ i, C.edge i = e)
    (p : I → Law Bool) (a : ∀ i b, 0 < (p i).mass b) (t : P.Nonempty) :
    Grounded C.circuit.wiring p (pins C P) := by
  intro U b h
  have r (w : I → Bool) : Closed (wire C w) U :=
    h w (prod_pos fun i _ => a i _)
  have same (i j : I) (x : X) : (i,x) ∈ U ↔ (j,x) ∈ U := by
    obtain ⟨k,q,rfl⟩ := C.circuit.reaches j i
    clear q
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      have d := r (fun _ => false) (C.circuit.next^[k] j,x)
      simp only [wire,Circuit.perm_mk,Circuit.action,Bool.false_eq_true,↓reduceIte,
        Equiv.refl_apply] at d
      exact d.trans ih
  have s : ∀ e ∈ G.edges, (t₀ C,e.x) ∈ U ↔ (t₀ C,e.y) ∈ U := by
    intro e he
    obtain ⟨i,rfl⟩ := covers e he
    refine (same _ i _).trans (Iff.trans ?_ (same (C.circuit.next i) _ _))
    have l := r (fun _ => true) (i,(C.circuit.edge i).x)
    simpa [wire,Circuit.action] using! l.symm
  obtain ⟨y,hy⟩ := t
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨i,x⟩ hx
  have u := (chart_constant Z (fun x => (t₀ C,x) ∈ U) s x y).mp ((same _ _ _).mp hx)
  exact disjoint_left.mp b ((in_face ..).mpr ⟨rfl,hy⟩) u


omit [DecidableEq S] in
theorem square_cap {M : ℝ} (u : S → ℝ) (b : ∀ x, |u x| ≤ M) (U : Finset S) :
    (∑ x ∈ U, u x)^2 ≤ (Fintype.card S * M)^2 := by
  by_cases e : U.Nonempty
  · obtain ⟨x,_⟩ := e
    have m := (abs_nonneg _).trans (b x)
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun x _ => b x).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ U) m
  simp [not_nonempty_iff_eq_empty.mp e,sq_nonneg]

theorem weighted_bound {P : Finset S} {M : ℝ} (u : S → ℝ) (b : ∀ x, |u x| ≤ M) :
    |weighted π P u| ≤ (Fintype.card S + 2) * (Fintype.card S * M)^2 := by
  rw [abs_of_nonneg (weighted_nonneg π P u),weighted,add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · split
    · have d (x) (hx : x ∈ P) :
          tailFlow π P u x ^ 2 ≤ (Fintype.card S * M)^2 := by
        have l := (pin_live π hx).lag_lt
        have m := (abs_nonneg _).trans (b x)
        rw [tailFlow,← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun _ _ => b _).trans ?_)
        rw [sum_const,nsmul_eq_mul,card_range]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt l)) m
      refine (sum_le_sum d).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ P) (sq_nonneg _)
    positivity
  split
  · exact square_cap u b _
  positivity


end PeriodFlow


end Current

end PD3
