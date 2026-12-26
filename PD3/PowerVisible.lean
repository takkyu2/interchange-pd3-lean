module

public import PD3.PowerFinite

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {ι : Type} [Fintype ι] (c : Wiring S G) (P : Finset S)
  (ρ : ι → ℝ) (g : ι → S → S → ℝ) (w : G → Bool)

omit [Fintype G] [Fintype ι] in
theorem observed {A : Finset S} (h : A ⊆ P) :
    flow c g w (screen (c.perm w) P A) =
      closedFlow c P g w + fun i => ∑ x ∈ A, stepFlow c P g w x i := by
  funext i
  have a : Set.PairwiseDisjoint (↑A : Set S) (inputs (c.perm w) P) :=
    fun _ k _ t n => disjoint_left.mpr fun _ u v => n (input_unique (h k) (h t) u v)
  rw [flow,totalFlow,screen,sum_union (dead_screen h).symm,sum_biUnion a,Pi.add_apply]
  exact congrArg (_ + ·) (sum_congr rfl fun _ k => (Parts.flow _ (h k) _).symm)

omit [Fintype S] [Fintype G] in
theorem arc_accumulation (q : ∀ i, 0 ≤ ρ i) {A : Finset S} (h : A ⊆ P) :
    quad ρ (fun i => ∑ x ∈ A, stepFlow c P g w x i) ≤ A.card * arcs c P ρ g w := by
  have k (i) : (∑ x ∈ A, stepFlow c P g w x i)^2 ≤
      (A.card:ℝ) * ∑ x ∈ A, stepFlow c P g w x i ^ 2 := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one]
      using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun x => stepFlow c P g w x i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (f := arcSize c P ρ g w) h (fun _ _ _ => qpos q _))
    (Nat.cast_nonneg A.card))
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (k i) (q i)).trans_eq ?_
  simp only [arcSize,quad,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

omit [Fintype G] in
theorem observed_square (q : ∀ i, 0 ≤ ρ i) {A : Finset S} (h : A ⊆ P) {e : ℕ} (k : A.card ≤ e) :
    quad ρ (flow c g w (screen (c.perm w) P A)) ≤
      2*(e+1:ℝ)*total c P ρ g w := by
  rw [observed c P g w h]
  have b := (arc_accumulation c P ρ g w q h).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k) (arcs_pos c P g w q))
  refine (quad_add q _ _).trans ?_
  change 2*(signed c P ρ g w + _) ≤ _
  have t := signed_pos c P g w q
  have u := cycles_pos c P g w q
  have v := arcs_pos c P g w q
  unfold total
  linarith only [b,v,u,mul_nonneg (Nat.cast_nonneg e) (add_nonneg t u)]

end Current.Moment

end PD3
