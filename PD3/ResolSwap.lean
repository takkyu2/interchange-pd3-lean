module

public import PD3.ResolBarrier

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3



open Toth34 Toth34.Readers Toth34.Route
namespace Current
namespace Resol
open Damped
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {P A : Finset S} {x y z : S} {r t a b : ℝ}

variable {Ω : Type} [Fintype Ω] (μ : Law Ω) {M δ : ℝ}

def cov (F G : Ω → ℝ) := μ.E (fun w => F w * G w) - μ.E F * μ.E G

def Preserves (join : Ω → Ω → Ω) : Prop :=
  ∀ f : Ω → ℝ, (μ.E fun u => μ.E fun w => f (join u w)) = μ.E f

theorem cov_le (F H : Ω → ℝ) (a : ∀ x, |F x| ≤ M) (b : ∀ x, |H x| ≤ M) :
    cov μ F H ≤ 2*M^2 := by
  have i := (abs_average μ F).trans ((μ.mono a).trans_eq (μ.const _))
  have j := (abs_average μ H).trans ((μ.mono b).trans_eq (μ.const _))
  have w : - M^2 ≤ μ.E F * μ.E H := (abs_le.mp (show |μ.E F * μ.E H| ≤ M^2 by
    rw [abs_mul,pow_two]
    exact mul_le_mul i j (abs_nonneg _) ((abs_nonneg _).trans i))).1
  have v : μ.E (fun x => F x * H x) ≤ M^2 := by
    refine (μ.mono (g := fun _ => M^2) (fun x => (le_abs_self _).trans ?_)).trans_eq (μ.const _)
    rw [abs_mul,pow_two]
    exact mul_le_mul (a _) (b _) (abs_nonneg _) ((abs_nonneg _).trans i)
  unfold cov
  linarith only [v,w]

theorem cov_swap (F H D B : Ω → ℝ) (a : ∀ x, |F x| ≤ M) (b : ∀ x, |H x| ≤ M)
    {join : Ω → Ω → Ω} (k : Preserves μ join)
    (e : ∀ x y, |F (join x y)-F x| ≤ δ + D (join x y) + D x)
    (j : ∀ x y, |H (join x y)-H y| ≤ δ + B (join x y) + B y) :
    cov μ F H ≤ 2*M*(δ + μ.E D + μ.E B) := by
  have l (x y : Ω) :
      F (join x y) * H (join x y) - F x * H y ≤
      (δ + D (join x y) + D x)*M + (δ + B (join x y) + B y)*M := by
    rw [show F (join x y)*H (join x y) - F x*H y =
      (F (join x y)-F x)*H (join x y) + (H (join x y)-H y)*F x by ring]
    apply add_le_add
    · apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (e x y) (b _) (abs_nonneg _) ((abs_nonneg _).trans (e x y))
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (j x y) (a _) (abs_nonneg _) ((abs_nonneg _).trans (j x y))
  have t := μ.mono (fun x => μ.mono (l x))
  simp only [Law.sub,Law.const_mul,Law.mul_const,Law.const,Law.add,k D,k B] at t
  rw [k (fun x => F x * H x)] at t
  unfold cov
  linarith only [t]


variable {X : Type}

theorem variance_eq (F : Ω → ℝ) : spread μ F = μ.E (fun w => F w ^ 2) - μ.E F ^ 2 := by
  simp only [spread,sub_sq,Law.add,Law.sub,Law.const,Law.mul_const,Law.const_mul]
  ring

theorem variance_sum (T : Finset X) (F : X → Ω → ℝ) :
    spread μ (fun w => ∑ x ∈ T, F x w) = ∑ x ∈ T, ∑ y ∈ T, cov μ (F x) (F y) := by
  rw [variance_eq]
  simp only [pow_two,sum_mul,mul_sum,Law.sum,cov,sum_sub_distrib]
  congr 1 <;> exact sum_comm

theorem spread_screen (T : Finset X) (F D : X → Ω → ℝ) (N : X → Finset X) {L : ℝ}
    (j : ∀ x, ((N x).card : ℝ) ≤ L) (n : 0 ≤ M) (d : 0 ≤ δ)
    (a : ∀ x, ∀ w, |F x w| ≤ M) (b : ∀ x, 0 ≤ μ.E (D x))
    (e : ∀ x y, y ∉ N x →
      cov μ (F x) (F y) ≤ 2*M*(δ + μ.E (D x) + μ.E (D y))) :
    spread μ (fun w => ∑ x ∈ T, F x w) ≤
    T.card * L * (2*M^2) + 2*M*(δ*T.card^2 + 2*T.card * ∑ x ∈ T, μ.E (D x)) := by
  classical
  let U := fun x y => 2*M*(δ + μ.E (D x) + μ.E (D y))
  have s (x) (y) : cov μ (F x) (F y) ≤ (if y ∈ N x then 2*M^2 else 0) + U x y := by
    by_cases q : y ∈ N x
    · rw [ite_eq_left q]
      exact (cov_le μ _ _ (a x) (a y)).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (add_nonneg (add_nonneg d (b _)) (b _))))
    rw [ite_eq_right q,zero_add]
    exact e x y q
  have l (x) : ∑ y ∈ T, cov μ (F x) (F y) ≤ L*(2*M^2) + ∑ y ∈ T, U x y := by
    apply (sum_le_sum fun y _ => s x y).trans
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right (le_trans ?_ (j x)) (by positivity)) le_rfl
    exact_mod_cast card_le_card (show T.filter (fun y => y ∈ N x) ⊆ N x from
      fun _ h => (mem_filter.mp h).2)
  rw [variance_sum]
  apply (sum_le_sum fun x _ => l x).trans_eq
  simp only [U,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  ring



omit [Fintype Ω] in
theorem oscillation {F : Ω → ℝ} {A : Ω → Prop} (a : ∀ w, |F w| ≤ M)
    (d : 0 ≤ δ) {x y : Ω} (e : ¬ A x → ¬ A y → |F x - F y| ≤ δ) :
    |F x - F y| ≤ δ + 2*M*ind (A x) + 2*M*ind (A y) := by
  have n := (abs_nonneg _).trans (a x)
  have j := (abs_sub ..).trans (add_le_add (a x) (a y))
  by_cases i : A x
  · rw [ind_true i,mul_one]
    linarith only [j,d,mul_nonneg (show 0 ≤ 2*M by positivity) (ind_mem (A y)).1]
  rw [ind_false i,mul_zero,add_zero]
  by_cases k : A y
  · rw [ind_true k,mul_one]
    linarith only [d,j]
  rw [ind_false k,mul_zero,add_zero]
  exact e i k

theorem spread_close {F H : Ω → ℝ} (e : ∀ w, 0 < μ.mass w → |F w - H w| ≤ δ) :
    spread μ F ≤ 2 * spread μ H + 2 * δ^2 := by
  have a := spread_add μ H (fun w => F w - H w) 0
  simp only [add_sub_cancel,sub_zero] at a
  refine a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  refine (μ.mono_on (g := fun _ => δ^2) (fun w i => ?_)).trans_eq (μ.const _)
  exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (e w i) _)


end Resol
end Current

end PD3
