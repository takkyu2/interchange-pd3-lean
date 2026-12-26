module

public import PD3.Lower
public import PD3.PayRows

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Grid Toth34.Route
open Contact Parts Real
namespace Gap
namespace Fine

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J j k r R H : ℕ} (C : Chart 3 N G) {t q m : ℝ}

def dense (π : Equiv.Perm X) (P : Finset X) (k : ℕ) :=
  ∀ x, Long π x k → ¬ Disjoint (path π x k) P

theorem dense.small {π : Equiv.Perm X} {P : Finset X} (d : dense π P k) :
    Contact.small π P k := by
  intro x hx
  rw [Parts.card _ hx]
  by_contra! n
  have l := (Splice.no_pin hx (π := π) (r := k)).mp (by omega)
  apply d x (fun j hj e => l j hj (e.symm ▸ hx))
  apply disjoint_left.mpr
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact l j (mem_range.mp hj)

theorem dense.active {π : Equiv.Perm X} {P : Finset X} (d : dense π P k) (s : k ≤ r)
    {x : X} (l : Long π x r) : x ∈ space π P := by
  obtain ⟨y,v,w⟩ := not_disjoint_iff.mp (d x fun i hi => l i (hi.trans_le s))
  obtain ⟨i,_,rfl⟩ := mem_image.mp v
  exact mem_space.mpr ⟨i,w⟩

theorem missed (a : 0 ≤ t) (b : t ≤ 1) (U : Finset X) :
    (chooseSet X t).prob (Disjoint U) ≤ exp (-(U.card:ℝ) * t) := by
  rw [choose_void a b,neg_mul,← mul_neg,exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr b) (by linarith [add_one_le_exp (-t)]) _

theorem miss (a : 0 ≤ t) (b : t ≤ 1) (π : Equiv.Perm X) (k : ℕ) :
    (chooseSet X t).prob (fun P => ¬dense π P k) ≤ vol X * exp (-(k:ℝ)*t) := by
  let A := fun x P => Long π x k ∧ Disjoint (path π x k) P
  have y (x) : (chooseSet X t).prob (A x) ≤ exp (-(k:ℝ)*t) := by
    by_cases g : Long π x k
    · simpa only [A,g,true_and,path_card g] using missed a b (path π x k)
    simp [Law.prob,A,g,(exp_pos _).le]
  refine ((chooseSet X t).prob_le_sum univ A ?_).trans ((sum_le_sum (fun x _ => y x)).trans_eq ?_)
  · intro P h
    by_contra n
    exact h fun x u v => n ⟨x,mem_univ _,u,v⟩
  rw [sum_const,nsmul_eq_mul,card_univ]
  rfl

theorem empty (a : 0 ≤ t) (b : t ≤ 1) :
    (chooseSet X t).prob (fun P => ¬P.Nonempty) ≤ exp (-vol X*t) := by
  refine ((chooseSet X t).prob_mono (B := Disjoint univ) ?_).trans ?_
  · intro P h
    exact disjoint_left.mpr fun y _ k => h ⟨y,k⟩
  simpa [vol] using missed a b (univ : Finset X)

theorem crowded (a : 0 ≤ t) (b : t ≤ 1) (l : 4*(vol X*t) ≤ m) :
    (chooseSet X t).prob (fun P => m < (P.card:ℝ)) ≤ exp (-m/2) := by
  rw [Law.prob,chooseSet,marks,Law.image_E]
  exact Flags.too_many a b univ (by rwa [card_univ])

theorem forced (a : 0 ≤ t) (b : t ≤ 1/2) (x : X) (f : Finset X → ℝ)
    (p : ∀ U, 0 ≤ f U) :
    (chooseSet X t).E (fun U => ind (x ∈ U) * f U) ≤
    (chooseSet X t).E (fun U => ind (x ∉ U) * f (insert x U)) := by
  have d := choose_force a (show t ≤ 1 by linarith) x
  rw [d]
  let g := fun U => f (insert x U)
  have n : 0 ≤ (chooseSet X t).E g := Law.nonneg_E _ (fun _ => p _)
  have h (U) : ind (x ∉ U) * g U = g U - ind (x ∈ U) * g U := by
    by_cases u : x ∈ U <;> simp [u]
  change t*(chooseSet X t).E g ≤ (chooseSet X t).E (fun U => ind (x ∉ U)*g U)
  simp_rw [h]
  rw [Law.sub,d,show (fun U => g (insert x U)) = g by funext y; simp [g]]
  nlinarith

theorem prob_or {Ω : Type} [Fintype Ω] (μ : Law Ω) {P U V : Ω → Prop} {x y : ℝ}
    (h : μ.prob U ≤ x) (l : μ.prob V ≤ y) (s : ∀ z, P z → U z ∨ V z) :
    μ.prob P ≤ x+y := by
  refine le_trans ?_ (add_le_add h l)
  unfold Law.prob
  rw [← Law.add]
  exact μ.mono fun z => (ind_mono (s z)).trans (ind_or ..)

end Fine
end Gap

end PD3
