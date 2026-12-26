module

public import PD3.VisitCost

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) (A : Finset I) (u : I × X → ℝ)
  {G : Ground X} {low K : ℝ} {h : I → Bool} {l : List I}

open Alarm Current
variable {N B J r R H : ℕ} (C : Chart 3 N G) {q F : ℝ} {m v : List I}

theorem row_work (a : D.Active) (f : X → ℝ) :
    D.work A (D.field A f) = 2 * ∑ x, D.potentialAt (D.field A f) x * f x := by
  let u := D.field A f
  have h (z : I × X) : u z * (u z - transition (D.reset A) D.p u z) =
      u z * D.loadRow f z := by
    by_cases s : z ∈ D.cut
    · rw [show u z = 0 from D.field_zero A a f z s,zero_mul,zero_mul]
    rw [show u z - transition (D.reset A) D.p u z = _
      from green_interior (D.ground A a) (D.loadRow f) s]
  rw [work,dissipation_eq,sum_congr rfl (fun z _ => h z),Fintype.sum_prod_type,sum_comm]
  simp [loadRow,potentialAt,u]

theorem row_bound (a : D.Active) (f : X → ℝ) (s : ∑ x, f x = 0)
    (d : ∀ x, |f x| ≤ 8) (j : ∀ x ∉ D.unseen, f x = 0) (α : ℝ) :
    D.work A (D.field A f) ≤ 16 * ∑ x ∈ D.unseen, |D.potentialAt (D.field A f) x - α| := by
  let u := D.potentialAt (D.field A f)
  have g : ∑ x, u x * f x = ∑ x ∈ D.unseen, (u x - α) * f x := by
    rw [sum_subset (subset_univ D.unseen) (fun x _ k => by rw [j x k,mul_zero])]
    simp only [sub_mul,sum_sub_distrib,← mul_sum,s,mul_zero,sub_zero]
  rw [D.row_work A a,g,show (16:ℝ) = 2*8 by norm_num,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  exact (le_abs_self _).trans (by
    rw [abs_mul,mul_comm 8]
    exact mul_le_mul_of_nonneg_left (d x) (abs_nonneg _))

theorem cost_work (a : D.Active) (e : D.p = Flags.rates low h)
    (z : 0 < low) (b : low ≤ 1/2) (c : Flags.Complete D.C G l K h)
    (p : 0 ≤ K) (o : D.C.order = l ++ m) (t : ∀ i ∈ l, i ∉ A)
    (g : RangeOK B N J) (amp : Ample B) (rn : R ≤ N) (q₀ : 0 ≤ q)
    (edges : ∀ i, D.C₀.edge i ∈ G.edges) (w : D.accessible C B J r H R q (l ++ v))
    (fc : (D.marked.card:ℝ) ≤ F)
    (f : X → ℝ) (s : ∑ x, f x = 0) (d : ∀ x, |f x| ≤ 8) (j : ∀ x ∉ D.unseen, f x = 0) :
    D.work A (D.field A f) ≤ (16 * factor X B J r R K low F)^2 := by
  obtain ⟨α,y⟩ := D.centered A (D.field A f) C a e z b c (D.field_stable A a f)
    p o t g amp rn q₀ edges w fc (D.field_zero A a f)
  let E := D.work A (D.field A f)
  have y₀ : 0 ≤ E := D.work_nonnegative A _
  have b₀ : E ≤ 16 * factor X B J r R K low F * Real.sqrt E := by
    rw [mul_assoc]
    exact (D.row_bound A a f s d j α).trans (mul_le_mul_of_nonneg_left y (by norm_num))
  rcases y₀.eq_or_lt with n|n
  · exact n.ge.trans (sq_nonneg _)
  have b₁ := (Real.mul_self_sqrt y₀).le.trans b₀
  have l : Real.sqrt E ≤ 16 * factor X B J r R K low F := by
    exact le_of_mul_le_mul_right b₁ (Real.sqrt_pos.2 n)
  exact (Real.sq_sqrt y₀).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) l _)

def rowError (X : Type) [Fintype X] (B J r R : ℕ) (K low F : ℝ) :=
  128*vol X + 2 * (16 * factor X B J r R K low F)^2

omit [DecidableEq X] in
theorem rowError_nn (B J r R : ℕ) (K low F : ℝ) :
    0 ≤ rowError X B J r R K low F := by unfold rowError vol; positivity

def staticLoad (f : X → ℝ) (z _ : I × X) := D.loadRow f z

theorem row_price (f : X → ℝ) (d : ∀ x, |f x| ≤ 8) :
    Current.energy (D.reset A) D.p D.cut (D.staticLoad f) ≤
      128*vol X + 2 * D.work A (D.field A f) := by
  have e : potential (D.reset A) D.p D.cut (D.staticLoad f) = D.field A f := by
    unfold potential field
    congr 1
    ext z
    simp [drift,row,staticLoad,Law.const]
  have h (z : I × X) :
      (joint D.p).E (fun v => row (D.reset A) (correct (D.staticLoad f) (D.field A f)) v z ^ 2)
      ≤ 2*D.loadRow f z^2 + 2 * D.unitEnergy A (D.field A f) z := by
    unfold unitEnergy
    rw [← Law.const_mul]
    have a (t : ℝ) : (D.loadRow f z + t)^2 ≤ 2*D.loadRow f z^2 + 2*t^2 := by
      linarith [sq_nonneg (D.loadRow f z - t)]
    refine le_trans ((joint D.p).mono (g := fun v => 2*D.loadRow f z^2 +
      2*(D.field A f ((D.reset A).perm v z) - D.field A f z)^2) ?_) ?_
    · intro v
      unfold row correct staticLoad
      rw [add_sub_assoc]
      exact a _
    rw [Law.add,Law.const]
  have t : ∑ z, 2 * D.loadRow f z ^ 2 ≤ 128*vol X := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [loadRow,ite_pow,zero_pow (by decide : 2 ≠ 0),mul_ite,mul_zero,
      sum_ite_eq',mem_univ,ite_true]
    rw [mul_comm,vol,← card_univ,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x _ => by
      have b := pow_le_pow_left₀ (abs_nonneg _) (d x) 2
      rw [sq_abs] at b
      linarith
  rw [Current.energy,e,freshEnergy]
  refine (sum_le_sum (fun z _ => h z)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add t (by rw [← mul_sum]; exact le_rfl)


def allPower (P : Finset (I × X)) (f : X → ℝ) (π : Equiv.Perm (I × X)) :=
  ∑ z ∈ P, tailFlow π P (D.loadRow f) z ^ 2

theorem cond_row (a : D.Active) (e : D.p = Flags.rates low h)
    (z : 0 < low) (b : low ≤ 1/2) (c : Flags.Complete D.C G l K h)
    (p : 0 ≤ K) (o : D.C.order = l ++ m) (t : ∀ i ∈ l, i ∉ A)
    (g : RangeOK B N J) (amp : Ample B) (rn : R ≤ N) (q₀ : 0 ≤ q)
    (edges : ∀ i, D.C₀.edge i ∈ G.edges) (w : D.accessible C B J r H R q (l ++ v))
    (fc : (D.marked.card:ℝ) ≤ F)
    (f : X → ℝ) (s : ∑ x, f x = 0) (d : ∀ x, |f x| ≤ 8) (j : ∀ x ∉ D.unseen, f x = 0) :
    (joint D.p).cond (observe D.C D.P D.Q D.y A) D.w
      (fun w => D.allPower D.cut f (D.C₀.perm w)) ≤ rowError X B J r R K low F := by
  have k := D.cost_work A C a e z b c p o t g amp rn q₀ edges w fc f s d j
  have y := D.row_price A f d
  refine ((D.cell A).conditional a (D.allPower D.cut f)).le.trans ?_
  have r : Current.marked (D.reset A) D.p D.cut (D.allPower D.cut f) =
      (joint D.p).E (arcPower (D.reset A) D.cut (D.staticLoad f)) := by
    apply Law.congr
    intro w
    by_cases u : Clear ((D.reset A).perm w) D.cut
    · rw [arcPower,ite_eq_left u,ind_true u,one_mul]
      rfl
    rw [arcPower,ite_eq_right u,ind_false u,zero_mul]
  change Current.marked (D.reset A) D.p D.cut (D.allPower D.cut f) / clearProb (D.reset A) D.p D.cut ≤ _
  rw [r]
  exact (conditional_bound (D.ground A a) (show Conserved _ (D.staticLoad f) from
    fun _ _ => rfl)).trans (y.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left k (by norm_num))))

end Probe
end Gap

end PD3
