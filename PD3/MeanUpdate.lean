module

public import PD3.GateUpdate

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)
theorem one_query (i : Option G) (f : (G → Bool) → ℝ) (w : G → Bool) (e : f w = 0)
    (h : ∀ k, i ≠ some k → Ignores k f) :
    ∑ k, (p k).E (fun b => f (update w k b)) = (joint p).E f := by
  have a (k) (b : i ≠ some k) : (p k).E (fun t => f (update w k t)) = 0 :=
    (congrFun (refresh_const p (h k b)) w).trans e
  cases i with
  | none =>
    have z (u) : f u = 0 := (ignores_all (fun k => h k (by simp)) u w).trans e
    simp [funext z]
  | some i =>
    rw [sum_eq_single i]
    · have m (k) : Ignores k (refresh p i f) := by
        by_cases t : k = i
        · subst k
          exact ignores_refresh p i f
        exact (h k (by simp [Ne.symm t])).refresh_ne p t
      rw [← joint_refresh p i f]
      exact ((joint p).const _).symm.trans
        ((joint p).congr fun u => ignores_all m w u)
    · intro k _ t
      exact a k (by simp [Ne.symm t])
    simp

omit [DecidableEq S] [Fintype S] in
theorem update_rows (A : Finset S) (g : S → S → ℝ)
    (w : G → Bool) (F : S → ℝ → ℝ) (e : ∀ z, F z (row c g w z) = 0) :
    (∑ i, (p i).E (fun b => ∑ z ∈ A, F z (row c g (update w i b) z))) =
      (joint p).E (fun v => ∑ z ∈ A, F z (row c g v z)) := by
  simp only [Law.sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => one_query p (c.query z)
    (fun v => F z (row c g v z)) w (e z) ?_
  intro k a v b
  exact congrArg (F z) (row_local (c := c) g z k a v b)

variable {c} {g : S → S → ℝ}

theorem update_defect (P : Finset S) (w : G → Bool) :
    (∑ i, (p i).E (fun b =>
      defect (c.perm w) P (row c g w) (row c g (update w i b)))) =
      (joint p).E (fun v => defect (c.perm w) P (row c g w) (row c g v)) := by
  let π := c.perm w
  let a := row c g w
  let u := fun z b => a z ^ 2 - b ^ 2 + 2*headFlow π P a z*(a z-b)
  let m := fun z b => 2*(∑ z ∈ dead π P, a z)*(a z-b)
  have b₁ := update_rows c p univ g w u (fun z => by simp [u,a])
  have b₂ := update_rows c p (dead π P) g w m (fun z => by simp [m,a])
  simp only [u,a,π] at b₁
  simp only [m,a,π,← mul_sum] at b₂
  by_cases b : Clear (c.perm w) P
  · simp only [clear_defect b,free,b₁]
  by_cases d : Single (c.perm w) P
  · simp only [defect,trapped,b,d,↓reduceIte,zero_add,b₂]
  simp [defect,b,d]

theorem avg_cancel (h : Conserved c g) (P : Finset S) :
    (joint p).E (fun w => (joint p).E (fun v =>
      defect (c.perm w) P (row c g w) (row c g v))) = 0 := by
  let D := fun w v => defect (c.perm w) P (row c g w) (row c g v)
  have e (i) := swap_zero p i D (fun w b => gate_cancel h P w i b)
  simp_rw [← update_defect p]
  rw [Law.sum _ _ (fun i w => (p i).E (fun b => D w (update w i b)))]
  exact sum_eq_zero fun i _ => e i

end Current

end PD3
