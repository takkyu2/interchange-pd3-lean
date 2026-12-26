module

public import Toth34.Products

/-! A variance estimate on the finite gate product, retaining the
activation probabilities as the time mesh tends to zero. -/

@[expose] public section
noncomputable section
open Classical Finset Function Toth34 Toth34.Readers

namespace PD3

theorem bool_variance (q : Law Bool) (f : Bool → ℝ) :
    q.E (fun a => f a ^ 2) - q.E f ^ 2 =
      q.mass true * q.mass false * (f true - f false)^2 := by
  have t : q.mass false = 1 - q.mass true := by linarith [q.bool_norm]
  rw [Law.E,Law.E,Fintype.sum_bool,Fintype.sum_bool,t]
  ring

variable {I : Type} [DecidableEq I] [Fintype I]
def ChangesBy (f : (I → Bool) → ℝ) (c : ℝ) :=
  ∀ x i a b, |f (update x i a) - f (update x i b)| ≤ c

omit [Fintype I] in
theorem ChangesBy.average {f : (I → Bool) → ℝ} {c : ℝ}
    (h : ChangesBy f c) (p : I → Law Bool) (i : I) :
    ChangesBy (refresh p i f) c := by
  intro x j a b
  rw [refresh,refresh,← Law.sub]
  have bound (t) :
      |f (update (update x j a) i t) - f (update (update x j b) i t)| ≤ c := by
    by_cases e : j = i
    · subst j
      rw [update_idem,update_idem]
      simpa using h x i t t
    rw [update_comm e,update_comm e]
    exact h _ j a b
  apply abs_le.mpr
  constructor
  · rw [← (p i).const (-c)]
    exact (p i).mono fun t => (abs_le.mp (bound t)).1
  rw [← (p i).const c]
  exact (p i).mono fun t => (abs_le.mp (bound t)).2

theorem ChangesBy.single {f : (I → Bool) → ℝ} {c : ℝ}
    (h : ChangesBy f c) (p : I → Law Bool) (i : I) :
    (joint p).E (fun x => f x ^ 2) - (joint p).E (fun x => refresh p i f x ^ 2) ≤
      (p i).mass true * c^2 := by
  rw [← joint_refresh p i (fun x => f x ^ 2),← Law.sub,
    ← (joint p).const ((p i).mass true * c^2)]
  apply Law.mono
  intro x
  unfold refresh
  rw [bool_variance (p i) (fun a => f (update x i a))]
  have a := h x i true false
  have b : (f (update x i true) - f (update x i false))^2 ≤ c^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) a _
  have t : (p i).mass false ≤ 1 := by linarith [(p i).bool_norm,(p i).nonneg true]
  exact mul_le_mul (mul_le_of_le_one_right ((p i).nonneg _) t) b
    (sq_nonneg _) ((p i).nonneg _)

theorem ChangesBy.product {f : (I → Bool) → ℝ} {c : ℝ} (h : ChangesBy f c)
    (p : I → Law Bool) :
    (joint p).E (fun x => f x ^ 2) - (joint p).E f ^ 2 ≤
      ∑ i, (p i).mass true * c^2 := by
  suffices ∀ (S : Finset I) (g : (I → Bool) → ℝ), ChangesBy g c →
      (∀ i ∉ S, Ignores i g) →
      (joint p).E (fun x => g x ^ 2) - (joint p).E g ^ 2 ≤
        ∑ i ∈ S, (p i).mass true * c^2 from
    this univ f h (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro g _ e
    have eq : g = fun _ => g (fun _ => false) :=
      funext fun x => ignores_all (fun i => e i (notMem_empty _)) x _
    rw [eq]
    simp
  | @insert i S hi ih =>
    intro g hg e
    have ignore (j) (hj : j ∉ S) : Ignores j (refresh p i g) := by
      by_cases a : j = i
      · subst j; exact ignores_refresh p i g
      exact (e j (by simp [a,hj])).refresh_ne p a
    have b := ih _ (hg.average p i) ignore
    rw [joint_refresh] at b
    rw [sum_insert hi]
    linarith only [hg.single p i,b]

end PD3
