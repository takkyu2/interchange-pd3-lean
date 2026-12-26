module

public import PD3.PoolWindow

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Pool

open Toth34 Toth34.Readers
variable {Ω A B C : Type} [Fintype Ω] (P : Law Ω) {F : Ω → A} {G : Ω → B}
  {H : Ω → C} {f g : Ω → ℝ} {x y : Ω} {a b t : ℝ}

variable {τ : Ω → ℝ} {ok : Ω → Prop}

def pass (ok : Ω → Prop) (x : Ω) := ind (ok x)
def remove (ok : Ω → Prop) (f : Ω → ℝ) (x : Ω) := ind (ok x) * f x

/-- The conditional probability of a good sample is retained as a factor,
so no inverse probability is needed even on very small cells. -/
def balance (F : Ω → A) (ok : Ω → Prop) (τ : Ω → ℝ) (x : Ω) :=
  avg P F (pass ok) x * remove ok τ x - avg P F (remove ok τ) x * pass ok x

theorem balance_out (F : Ω → A) (τ : Ω → ℝ) (e : ¬ok x) : balance P F ok τ x = 0 := by
  simp [balance,pass,remove,e]

theorem centered (F : Ω → A) (ok : Ω → Prop) (τ : Ω → ℝ) (x : Ω) :
    avg P F (balance P F ok τ) x = 0 := by
  unfold balance
  simp only [avg_sub,avg_pull P (avg_local P F _)]
  ring

theorem balance_le (F : Ω → A) (ok : Ω → Prop) (u : ∀ x, 0 < P.mass x → |τ x| ≤ 1)
    (h : 0 < P.mass x) : |balance P F ok τ x| ≤ 2 := by
  have a (x) (_ : 0 < P.mass x) : |pass ok x| ≤ 1 := by
    rw [pass,abs_of_nonneg (ind_mem _).1]; exact (ind_mem _).2
  have b (x) (hx : 0 < P.mass x) : |remove ok τ x| ≤ 1 := by
    rw [remove,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (a x hx)).trans (u x hx)
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (avg_bound P F a h)).trans (b x h))
    ((mul_le_of_le_one_left (abs_nonneg _) (avg_bound P F b h)).trans (a x h))).trans_eq (by norm_num)

theorem lost_norm (ok : Ω → Prop) (u : ∀ x, 0 < P.mass x → |τ x| ≤ 1) :
    norm₁ P (τ - remove ok τ) ≤ P.prob (fun x => ¬ ok x) := by
  refine P.mono_on fun x h => ?_
  by_cases e : ok x
  · simp [remove,e]
  simpa [remove,e] using u x h

theorem balance_near (F : Ω → A) (ok : Ω → Prop) (u : ∀ x, 0 < P.mass x → |τ x| ≤ 1) :
    norm₁ P (residue P F τ - balance P F ok τ) ≤ 4*P.prob (fun x => ¬ok x) := by
  let y := τ - remove ok τ
  let v := fun x => 1 - pass ok x
  have iy := lost_norm P ok u
  have iv : norm₁ P v ≤ P.prob (fun x => ¬ok x) := by
    refine P.mono fun x => ?_
    by_cases m : ok x <;> simp [v,pass,m]
  have e : norm₁ P (residue P F τ - balance P F ok τ) ≤
      norm₁ P y + norm₁ P (avg P F v) + norm₁ P (avg P F y) + P.prob (fun x => ¬ok x) := by
    unfold norm₁ Law.prob
    rw [← Law.add,← Law.add,← Law.add]
    refine P.mono_on fun x h => ?_
    have t : avg P F y x = avg P F τ x - avg P F (remove ok τ) x :=
      P.cond_sub F x _ _
    have a : avg P F v x = 1 - avg P F (pass ok) x := by
      simp only [v,avg_sub,avg_unit P F h]
    rw [t,a,Pi.sub_apply,residue,Pi.sub_apply]
    by_cases m : ok x
    · rw [balance,show pass ok x = 1 from ind_true m,
        show remove ok τ x = τ x by simp [remove,m],ind_false (not_not.mpr m)]
      rw [show τ x - avg P F τ x -
          (avg P F (pass ok) x * τ x - avg P F (remove ok τ) x * 1) =
        (1 - avg P F (pass ok) x)*τ x - (avg P F τ x-avg P F (remove ok τ) x) by ring]
      refine (abs_sub ..).trans ?_
      rw [abs_mul]
      linarith only [abs_nonneg (y x),mul_le_of_le_one_right
        (abs_nonneg (1-avg P F (pass ok) x)) (u x h)]
    rw [balance_out P F τ m,sub_zero,ind_true m]
    have b : y x = τ x := by simp [y,remove,m]
    rw [b]
    exact (abs_sub ..).trans (by linarith [avg_bound P F u h,abs_nonneg (1-avg P F (pass ok) x),abs_nonneg (avg P F τ x-avg P F (remove ok τ) x)])
  have l : norm₁ P y ≤ _ := iy
  have k : norm₁ P (avg P F v) ≤ _ := (avg_contract P F _).trans iv
  have j : norm₁ P (avg P F y) ≤ _ := (avg_contract P F _).trans l
  linarith only [e,l,k,j]

theorem balance_clip (F : Ω → A) (ok : Ω → Prop) (u : ∀ x, 0 < P.mass x → |τ x| ≤ 1)
    (f : Ω → ℝ) (hb : 0 ≤ b) :
    norm₁ P (fun x => (residue P F τ x - balance P F ok τ x)*f x) ≤
      4 * (norm₁ P (f - Harmonic.clip b ∘ f) + b*P.prob (fun x => ¬ok x)) := by
  let w := residue P F τ - balance P F ok τ
  apply le_trans (b := 4 * norm₁ P (f-Harmonic.clip b ∘ f) + b*norm₁ P w)
  · unfold norm₁
    rw [← Law.const_mul,← Law.const_mul,← Law.add]
    refine P.mono_on fun x hx => ?_
    have v : |w x| ≤ 4 :=
      (abs_sub ..).trans ((add_le_add (residue_bound P F u hx)
        (balance_le P F ok u hx)).trans_eq (by norm_num))
    change |w x*f x| ≤ 4*|f x-Harmonic.clip b (f x)|+b*|w x|
    rw [abs_mul]
    have e := abs_sub_abs_le_abs_sub (f x) (Harmonic.clip b (f x))
    linarith only [mul_le_mul_of_nonneg_right v (abs_nonneg (f x-Harmonic.clip b (f x))),
      mul_le_mul_of_nonneg_left e (abs_nonneg (w x)),
      mul_le_mul_of_nonneg_left (Harmonic.clip_range hb (f x)) (abs_nonneg (w x))]
  have d : norm₁ P w ≤ _ := balance_near P F ok u
  linarith only [mul_le_mul_of_nonneg_left d hb]

end Gap.Pool

end PD3
