module

public import PD3.RewindTrace

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Rewind
open Current Current.PeriodFlow

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]

variable {p : I → Law Bool} {q : ℝ} (a : ∀ i, (p i).mass true = q)

def size (w : I → Bool) := (Flags.count univ w:ℝ)

omit [DecidableEq I] in
theorem size_eq (w : I → Bool) : size w = ∑ i, ind (w i = true) :=
  (Flags.sum_mark univ (fun i => w i = true)).symm

theorem size_forced (i : I) (w : I → Bool) : size (update w i true) ≤ size w + 1 := by
  unfold size Flags.count
  have h : (univ.filter (fun j => update w i true j = true)) ⊆
      insert i (univ.filter (fun j => w j = true)) := by
    intro j hj
    by_cases e : j = i
    · simp [e]
    exact mem_insert_of_mem (by simpa [update_of_ne e] using hj)
  exact_mod_cast (card_le_card h).trans (card_insert_le _ _)

omit [DecidableEq I] in
theorem size_relabel (σ : Equiv.Perm I) (w : I → Bool) : size (w ∘ σ) = size w := by
  rw [size_eq,size_eq]
  exact Equiv.sum_comp σ (fun i => ind (w i = true))

include a in
theorem size_mean : (joint p).E size = (Fintype.card I:ℝ)*q := by
  have h (i : I) : (joint p).E (fun w => ind (w i = true)) = q := by
    rw [joint_eval p i (fun v => ind (v = true))]
    simp [Law.E,ind,a]
  simp_rw [show (size : (I → Bool) → ℝ) = _ from funext size_eq,Law.sum,h]
  simp

include a in
theorem relabel (σ : Equiv.Perm I) (F : (I → Bool) → ℝ) :
    (joint p).E (fun w => F (w ∘ σ)) = (joint p).E F := by
  let τ : Equiv.Perm (I → Bool) := ⟨fun w => w ∘ σ,fun w => w ∘ σ.symm,
    by intro w; ext; simp,by intro w; ext; simp⟩
  have e (i : I) (b : Bool) : (p i).mass b = (p (σ i)).mass b := by
    cases b
    · linarith only [(p i).bool_norm,(p (σ i)).bool_norm,a i,a (σ i)]
    exact (a i).trans (a _).symm
  unfold Law.E
  refine Eq.trans ?_ (Equiv.sum_comp τ (fun w => (joint p).mass w * F w))
  refine sum_congr rfl fun w _ => congrArg (· * F (w ∘ σ)) ?_
  change (∏ i, (p i).mass (w i)) = ∏ i, (p i).mass (w (σ i))
  exact (Equiv.prod_comp σ (fun i => (p i).mass (w i))).symm.trans
    (prod_congr rfl fun i _ => (e i _).symm)


include a in
theorem forced_pair {i j : I} (h : i ≠ j) :
    (joint p).E (fun w => ind (w i = true) * (ind (w j = true) * size w)) ≤
      q^2 * ((Fintype.card I:ℝ)*q + 2) := by
  have n : 0 ≤ q := (p i).nonneg true |>.trans_eq (a _)
  rw [joint_force p i true]
  simp only [update_of_ne h.symm]
  rw [joint_force p j true (fun w => size (update w i true)),a,a,pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ n
  apply mul_le_mul_of_nonneg_left _ n
  rw [← size_mean a,← (joint p).const 2,← Law.add]
  exact (joint p).mono fun w => by
    linarith only [size_forced i (update w j true),size_forced j w]


end Rewind
end Gap

end PD3
