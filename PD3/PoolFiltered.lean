module

public import PD3.PoolRestrict

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Pool

open Toth34 Toth34.Readers
variable {Ω A B C : Type} [Fintype Ω] (P : Law Ω) {F : Ω → A} {G : Ω → B}
  {H : Ω → C} {f g : Ω → ℝ} {x y : Ω} {a b t : ℝ}

open Toth34.Grid
open Harmonic (clip)
variable {T : Vec → Ω → Ω} {M N R : ℕ} {u v z : Vec} {τ : Ω → ℝ}

variable {ok : Ω → Prop}

theorem weighted_step (t : Stationary P T) (ok : Ω → Prop)
    (u : ∀ x, 0 < P.mass x → |τ x| ≤ 1) (hb : 0 ≤ b)
    (e : ∀ i, norm₁ P (slope T f i - clip b ∘ slope T f i) ≤ a)
    (m : b * P.prob (fun x => ¬ok x) ≤ a) (ha : 0 ≤ a)
    (F : Ω → A) (i : Fin 3) (z : Vec) (l : N ≤ R) :
    norm₁ P (fun x => (residue P F τ x - balance P F ok τ x) *
        (f (T (stride i N+z) x) - f (T z x))) ≤ R*(8*a) := by
  simp_rw [← slope_sum P t,mul_sum]
  refine (norm_list P (range N) (fun j x => (residue P F τ x - balance P F ok τ x) *
    slope T f i (path T i z j x))).trans ?_
  refine (sum_le_sum (g := fun _ => 8*a) fun j _ => ?_).trans ?_
  · have r := balance_clip P F ok u (slope T f i ∘ path T i z j) hb
    have p : Preserves P (path T i z j) := t.1 _
    have h : norm₁ P (slope T f i ∘ path T i z j - clip b ∘ (slope T f i ∘ path T i z j)) ≤ a :=
      (norm_shift P p (slope T f i - clip b ∘ slope T f i)).trans_le (e i)
    exact r.trans (by linarith only [h,m])
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity)

def filtered (P : Law Ω) (F : Ω → A) (ok : Ω → Prop) (τ f : Ω → ℝ) :=
  avg P F (fun x => balance P F ok τ x * f x)

theorem project_flat (t : Stationary P T)
    (u : ∀ x, 0 < P.mass x → |τ x| ≤ 1) (hb : 0 ≤ b)
    (e : ∀ i, norm₁ P (slope T f i - clip b ∘ slope T f i) ≤ a)
    (m : b * P.prob (fun x => ¬ok x) ≤ a) (ha : 0 ≤ a)
    (q : Close R 0 z)
    (c : norm₁ P (cov P F τ (fun x => f (T z x) - f x)) ≤ 24*R*a) :
    norm₁ P (filtered P F ok τ (fun x => f (T z x) - f x)) ≤ 48*R*a := by
  let w := residue P F τ - balance P F ok τ
  let φ (v : Vec) (x : Ω) := w x * f (T v x)
  have h : norm₁ P (φ z - φ 0) ≤ 3*(R*(8*a)) := by
    refine three_legs P q φ (fun i y k _ l => ?_)
    exact (by simpa only [φ,w,Pi.sub_def,mul_sub] using
      weighted_step P t ok u hb e m ha F i y l)
  let g (x : Ω) := f (T z x) - f x
  have l : filtered P F ok τ g = cov P F τ g - avg P F (φ z - φ 0) := by
    ext x
    unfold filtered cov avg
    rw [Pi.sub_apply,← P.cond_sub]
    apply P.cond_congr
    intro y _
    simp only [φ,w,g,Pi.sub_apply,t.2.1]
    ring

  change norm₁ P (filtered P F ok τ g) ≤ _
  rw [l]
  have n : norm₁ P (avg P F (φ z - φ 0)) ≤ 3*(R*(8*a)) :=
    (avg_contract P F _).trans h
  have b₁ : norm₁ P (cov P F τ g) ≤ 24*R*a := c
  refine le_trans (b := norm₁ P (cov P F τ g) + norm₁ P (avg P F (φ z - φ 0))) ?_
    (by linarith only [n,b₁])
  unfold norm₁
  rw [← Law.add]
  exact P.mono fun _ => abs_sub ..

theorem filtered_eq (F : Ω → A) (ok : Ω → Prop) (τ : Ω → ℝ)
    (h : ∀ y, 0 < P.mass y → F y = F x → ok y → f y = g y) :
    filtered P F ok τ f x = filtered P F ok τ g x := by
  apply avg_congr
  intro y hy e
  by_cases m : ok y
  · rw [h y hy e m]
  rw [balance_out P F τ m,zero_mul,zero_mul]

theorem filtered_zero (F : Ω → A) (ok : Ω → Prop) (τ : Ω → ℝ) (a : ℝ) (x : Ω) :
    filtered P F ok τ (fun _ => a) x = 0 := by
  unfold filtered
  have e : (fun y => balance P F ok τ y * a) = fun y => a * balance P F ok τ y :=
    funext fun _ => mul_comm ..
  rw [e,avg,Law.cond_mul]
  exact mul_eq_zero_of_right _ (centered P F ok τ x)

theorem filtered_sub (F : Ω → A) (ok : Ω → Prop) (τ f g : Ω → ℝ) (x : Ω) :
    filtered P F ok τ (fun y => f y-g y) x = filtered P F ok τ f x - filtered P F ok τ g x := by
  simp only [filtered,mul_sub,avg_sub]

theorem filtered_add (F : Ω → A) (ok : Ω → Prop) (τ f g : Ω → ℝ) (x : Ω) :
    filtered P F ok τ (fun y => f y+g y) x = filtered P F ok τ f x + filtered P F ok τ g x := by
  simp only [filtered,mul_add,avg,Law.cond_add]

theorem filtered_mul (F : Ω → A) (ok : Ω → Prop) (τ : Ω → ℝ) (a : ℝ) (f : Ω → ℝ) (x : Ω) :
    filtered P F ok τ (fun y => a*f y) x = a * filtered P F ok τ f x := by
  simp only [filtered,mul_left_comm (balance P F ok τ _) a,avg,Law.cond_mul]

theorem filtered_square (F : Ω → A) (ok : Ω → Prop)
    (u : ∀ x, 0 < P.mass x → |τ x| ≤ 1) (f : Ω → ℝ) (h : 0 < P.mass x) :
    (filtered P F ok τ f x)^2 ≤ 4 * avg P F (remove ok (fun y => f y^2)) x := by
  unfold filtered
  refine (avg_square P F _ h).trans ?_
  unfold avg
  rw [← Law.cond_mul]
  refine avg_mono P F x ?_
  intro y hy _
  by_cases m : ok y
  · simp only [remove,ind_true m,one_mul,mul_pow]
    have e := pow_le_pow_left₀ (abs_nonneg _) (balance_le P F ok u hy) 2
    norm_num [sq_abs] at e
    exact mul_le_mul_of_nonneg_right e (sq_nonneg _)
  simp [remove,m,balance_out P F τ m]

end Gap.Pool

end PD3
