module

public import PD3.CoarseStats

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

variable {D J : Finset I} {M t z m K θ : ℝ} {f : I → ℝ}

/-- One signed test suffices. The first argument after t is θ times H. -/
def score (K t a y : ℝ) := (a-K)*(y-K) - t*(a^2+1) - (y-K)^2/8

theorem score_point {x y : ℝ} (z K : ℝ) (p : 0 < t) (l : t ≤ 1) :
    t*((x-z)*(z-K) + 3/4*(z-K)^2) - 2*t^2*(x^2+K^2+1) - (y-z)^2 ≤
      t*score K t x y := by
  unfold score
  linarith only [sq_nonneg (t*x+(y-z)/2),sq_nonneg (t*K-(y-z)/2),
    mul_nonneg p.le (sq_nonneg ((y-z)-(z-K))),
    mul_nonneg (sub_nonneg.mpr l) (sq_nonneg (y-z)),sq_nonneg (t*K),
    sq_nonneg (y-z),sq_nonneg t]

theorem score_algebra {w u a y : ℝ} (p : 0 < t) (l : 10000000*t ≤ 1)
    (i : (a-z)^2 ≤ 900000*(t^2*(1+z^2))) (j : u ≤ 640000*(1+z^2))
    (k : y ≤ 80146*(t^2*(1+z^2)))
    (v : t*((a-z)*(z-K)+3/4*(z-K)^2) - 2*t^2*(u+K^2+1) - y ≤ t*w) :
    -(10000000*t*(1+K^2)) ≤ w := by
  have d : z^2 ≤ 2*(z-K)^2+2*K^2 := by linarith only [sq_nonneg (z-2*K)]
  apply le_of_mul_le_mul_left _ p
  linarith only [i,k,v,mul_le_mul_of_nonneg_left j (sq_nonneg t),
    sq_nonneg ((a-z)+t*(z-K)/2),mul_le_mul_of_nonneg_left d (sq_nonneg t),
    mul_le_mul_of_nonneg_right l (mul_nonneg p.le (sq_nonneg (z-K))),
    sq_nonneg t,sq_nonneg (t*K),sq_nonneg (t*(z-K))]

theorem score_mean {X : Type} [Fintype X] (μ : Law X) {A Y : X → ℝ}
    (p : 0 < t) (l : 10000000*t ≤ 1)
    (i : (μ.E A-z)^2 ≤ 900000*(t^2*(1+z^2)))
    (j : μ.E (fun x => A x ^ 2) ≤ 640000*(1+z^2))
    (k : μ.E (fun x => (Y x-z)^2) ≤ 80146*(t^2*(1+z^2))) :
    -(10000000*t*(1+K^2)) ≤ μ.E (fun x => score K t (A x) (Y x)) := by
  refine score_algebra p l i j k ?_
  have u := μ.mono (fun x => score_point (x := A x) (y := Y x) z K p (by linarith))
  simp only [Law.sub,Law.const_mul,Law.add,Law.const,Law.mul_const] at u
  exact u

theorem lower (e : B ⊆ S) (a : Thin S M f) (h : width B ≤ M)
    (g : width D ≤ M) (d : Fits B m θ t) (p : 0 < t) (l : 10000000*t ≤ 1) :
    -(10000000*t*(1+K^2)) ≤
      (shuffle S).E (fun σ => score K t (normalized S B D m θ f σ) (joined S B D f σ)) :=
  score_mean _ p l (normalized_mean e a h g d (by linarith))
    (normalized_square e a h g d (by linarith)) (normalized_energy e a h g d)

def shade (S J : Finset I) (f : I → ℝ) :=
  max (1 - width J^6*strain S f) 0

def keep (S J : Finset I) (m θ t : ℝ) (f : I → ℝ) :=
  ind (Fits (J ∩ S) m θ t) * shade S J f

omit [DecidableEq I] in
theorem shade_range (S J : Finset I) (f : I → ℝ) :
    0 ≤ shade S J f ∧ shade S J f ≤ 1 :=
  ⟨le_max_right ..,max_le (sub_le_self _
    (mul_nonneg (pow_nonneg (width_pos J).le _) (strain_nn ..))) zero_le_one⟩

theorem keep_range (S J : Finset I) (m θ t : ℝ) (f : I → ℝ) :
    0 ≤ keep S J m θ t f ∧ keep S J m θ t f ≤ 1 :=
  ⟨mul_nonneg (ind_mem _).1 (shade_range ..).1,
    (mul_le_of_le_one_left (shade_range ..).1 (ind_mem _).2).trans (shade_range ..).2⟩

theorem keep_good (v : 0 < keep S J m θ t f) :
    Fits (J ∩ S) m θ t ∧ Thin S (width J) f := by
  unfold keep at v
  by_cases h : Fits (J ∩ S) m θ t
  · rw [ind_true h,one_mul,shade,lt_max_iff] at v
    exact ⟨h,by unfold Thin; rcases v with l|l <;> linarith⟩
  simp [ind_false h] at v

theorem keep_error (S J : Finset I) (m θ t : ℝ) (f : I → ℝ) :
    1-keep S J m θ t f ≤ ind (¬Fits (J ∩ S) m θ t) + width J^6*strain S f := by
  by_cases h : Fits (J ∩ S) m θ t
  · rw [keep,ind_true h,one_mul,ind_false (not_not.mpr h),zero_add]
    exact sub_le_comm.mp (le_max_left ..)
  rw [keep,ind_false h,ind_true h,zero_mul,sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (width_pos J).le _) (strain_nn ..))

def witness (J : Finset I) (m θ t K : ℝ) (S : Finset I) (σ : Perm I) (f : I → ℝ) :=
  keep S J m θ t f * score K t (normalized S (J ∩ S) (J \ S) m θ f σ)
    (joined S (J ∩ S) (J \ S) f σ)

omit [Fintype I] [DecidableEq I] in
theorem width_le (e : B ⊆ S) : width B ≤ width S :=
  add_le_add (Nat.cast_le.mpr (card_le_card e)) le_rfl

theorem witness_mean (S J : Finset I) (m θ K : ℝ) (f : I → ℝ)
    (p : 0 < t) (l : 10000000*t ≤ 1) :
    -(10000000*t*(1+K^2)) ≤
      (shuffle S).E (fun σ => witness J m θ t K S σ f) := by
  rw [show (fun σ => witness J m θ t K S σ f) =
    fun σ => keep S J m θ t f * score K t (normalized S (J ∩ S) (J \ S) m θ f σ)
      (joined S (J ∩ S) (J \ S) f σ) from rfl,Law.const_mul]
  obtain ⟨u,v⟩ := keep_range S J m θ t f
  have w : -(10000000*t*(1+K^2)) ≤ 0 := neg_nonpos.mpr (by positivity)
  rcases u.eq_or_lt with z|z
  · rwa [← z,zero_mul]
  obtain ⟨d,a⟩ := keep_good z
  exact (show _ ≤ keep S J m θ t f * -(10000000*t*(1+K^2)) from by
    simpa using mul_le_mul_of_nonpos_right v w).trans
      (mul_le_mul_of_nonneg_left
        (lower inter_subset_right a (width_le inter_subset_left) (width_le sdiff_subset) d p l) u)

end Coarse
end Marks

end PD3
