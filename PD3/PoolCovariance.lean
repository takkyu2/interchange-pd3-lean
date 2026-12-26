module

public import PD3.PoolLevels

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Pool

open Toth34 Toth34.Readers
variable {Ω A B C : Type} [Fintype Ω] (P : Law Ω) {F : Ω → A} {G : Ω → B}
  {H : Ω → C} {f g : Ω → ℝ} {x y : Ω} {a b t : ℝ}

variable {τ : Ω → ℝ}
def residue (F : Ω → A) (τ : Ω → ℝ) := τ - avg P F τ

def cov (F : Ω → A) (τ f : Ω → ℝ) := avg P F (fun y => residue P F τ y * f y)

theorem deviation (F : Ω → A) (τ f : Ω → ℝ) (x : Ω) :
    cov P F τ f x = avg P F (fun y => τ y * f y) x - avg P F τ x * avg P F f x := by
  simp only [cov,residue,Pi.sub_apply,sub_mul,avg_sub,avg_pull P (avg_local P F τ)]

theorem cov_local (F : Ω → A) (τ f : Ω → ℝ) : Refines F (cov P F τ f) :=
  avg_local P _ _

theorem cov_avg (F : Ω → A) (τ f : Ω → ℝ) :
    P.E (cov P F τ f) = P.E (fun x => residue P F τ x * f x) := avg_total P F _

theorem cov_sub (F : Ω → A) (τ f g : Ω → ℝ) (x : Ω) :
    cov P F τ (fun y => f y - g y) x = cov P F τ f x - cov P F τ g x := by
  simp only [cov,mul_sub,avg_sub]

theorem cov_mul (F : Ω → A) (τ : Ω → ℝ) (a : ℝ) (f : Ω → ℝ) (x : Ω) :
    cov P F τ (fun y => a * f y) x = a * cov P F τ f x := by
  simp only [cov,mul_left_comm (residue P F τ _) a,avg,Law.cond_mul]

theorem cov_known (h : Refines F f) (τ : Ω → ℝ) (p : 0 < P.mass x) :
    cov P F τ f x = 0 := by
  have w := avg_congr P F x (f := f) (g := fun _ => f x) fun _ _ e => h e
  have l (y) : τ y * f y = f y * τ y := mul_comm ..
  simp only [deviation,l,avg_pull P h,w,avg_unit P F p]
  ring

theorem avg_bound (F : Ω → A) (h : ∀ y, 0 < P.mass y → |τ y| ≤ 1)
    (e : 0 < P.mass x) : |avg P F τ x| ≤ 1 :=
  (avg_abs P F _ _).trans ((avg_mono P F x (g := fun _ => 1)
    fun y hy _ => h y hy).trans_eq (avg_unit P F e _))

theorem residue_bound (F : Ω → A) (h : ∀ y, 0 < P.mass y → |τ y| ≤ 1)
    (e : 0 < P.mass x) : |residue P F τ x| ≤ 2 :=
  (abs_sub ..).trans ((add_le_add (h x e) (avg_bound P F h e)).trans_eq (by norm_num))

theorem cov_square (F : Ω → A) (h : ∀ y, 0 < P.mass y → |τ y| ≤ 1)
    (f : Ω → ℝ) (e : 0 < P.mass x) :
    cov P F τ f x ^ 2 ≤ 4 * avg P F (fun y => f y^2) x := by
  rw [cov,avg,avg,← P.cond_mul]
  refine (avg_square P F _ e).trans (avg_mono P F x ?_)
  intro y hy _
  rw [mul_pow]
  have m := pow_le_pow_left₀ (abs_nonneg _) (residue_bound P F h hy) 2
  rw [sq_abs] at m
  exact mul_le_mul_of_nonneg_right (m.trans (by norm_num)) (sq_nonneg _)

theorem cov_norm (F : Ω → A) (h : ∀ y, 0 < P.mass y → |τ y| ≤ 1) (f : Ω → ℝ) :
    norm₁ P (cov P F τ f) ≤
      norm₁ P (avg P F (fun y => τ y * f y)) + norm₁ P (avg P F f) := by
  unfold norm₁
  rw [← Law.add]
  refine P.mono_on fun x hx => ?_
  rw [deviation]
  refine (abs_sub ..).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (avg_bound P F h hx)

theorem cov_contract (F : Ω → A) (h : ∀ y, 0 < P.mass y → |τ y| ≤ 1) (f : Ω → ℝ) :
    norm₁ P (cov P F τ f) ≤ 2*norm₁ P f := by
  refine (avg_contract P F _).trans ?_
  unfold norm₁
  rw [← Law.const_mul]
  refine P.mono_on fun x hx => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (residue_bound P F h hx) (abs_nonneg _)

theorem cov_cost (F : Ω → A) (h : ∀ y, 0 < P.mass y → |τ y| ≤ 1) (f : Ω → ℝ) :
    P.E (fun x => (cov P F τ f x)^2) ≤ 4*P.E (fun x => f x^2) :=
  (P.mono_on fun _ hx => cov_square P F h f hx).trans_eq
    (by rw [Law.const_mul,avg_total])

theorem cov_recover (F : Ω → A) (h : ∀ y, 0 < P.mass y → |τ y| ≤ 1)
    (f : Ω → ℝ) (hb : 0 ≤ b) :
    |P.E (fun x => τ x*f x)| ≤ norm₁ P (cov P F τ f) +
      (norm₁ P (f - Harmonic.clip b ∘ f) + b*norm₁ P (avg P F τ)) := by
  let v := avg P F τ
  have t : P.E (fun x => τ x*f x) = P.E (cov P F τ f) + P.E (fun x => v x * f x) := by
    rw [cov_avg,← Law.add]
    exact P.congr fun x => by simp [residue,v,sub_mul]
  rw [t]
  refine (abs_add_le ..).trans (add_le_add (exp_abs ..) ((exp_abs ..).trans ?_))
  unfold norm₁
  rw [← Law.const_mul,← Law.add]
  refine P.mono_on fun x hx => ?_
  rw [abs_mul,Pi.sub_apply,comp_apply]
  have z : |v x| ≤ 1 := avg_bound P F h hx
  have y := abs_sub_abs_le_abs_sub (f x) (Harmonic.clip b (f x))
  change _ ≤ _ + b * |v x|
  linarith only [mul_le_mul_of_nonneg_left y (abs_nonneg (v x)),
    mul_le_mul_of_nonneg_left (Harmonic.clip_range hb (f x)) (abs_nonneg (v x)),
    mul_le_of_le_one_left (abs_nonneg (f x - Harmonic.clip b (f x))) z]

end Gap.Pool

end PD3
