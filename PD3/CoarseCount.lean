module

public import PD3.CoarseLift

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

open Real
variable {m η : ℝ}

theorem count_mgf (T : Finset I) (t : ℝ) (a : 0 ≤ p) (b : p ≤ 1) :
    (chooseSet I p).E (fun P => exp (t*((P ∩ T).card:ℝ))) ≤ exp (T.card*p*(exp t-1)) := by
  rw [chooseSet,marks_E]
  have k (r : I → Bool) : Toth34.Ports.selected r ∩ T = T.filter fun i => r i = true := by
    ext i
    simp [Toth34.Ports.selected,and_comm]
  simp only [k]
  exact Flags.mgf_le a b T t

def tilt (T : Finset I) (p m t : ℝ) (P : Finset I) :=
  exp (t*((P ∩ T).card - T.card*p) - 2*t^2*m)

theorem tilt_mean (T : Finset I) (t : ℝ) (a : 0 ≤ p) (b : p ≤ 1) (u : T.card*p ≤ m)
    (v : |t| ≤ 1) :
    (chooseSet I p).E (tilt T p m t) ≤ exp (-(t^2*m)) := by
  let y := -(t*(T.card*p)) - 2*t^2*m
  have e : tilt T p m t = fun P => exp y * exp (t*((P ∩ T).card:ℝ)) := by
    funext P
    rw [tilt,← exp_add]
    unfold y
    congr 1
    ring
  rw [e,Law.const_mul]
  refine (mul_le_mul_of_nonneg_left (count_mgf T t a b) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  unfold y
  have g := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le v)
  linarith only [mul_le_mul_of_nonneg_left g (mul_nonneg (Nat.cast_nonneg T.card) a),
    mul_le_mul_of_nonneg_left u (sq_nonneg t)]

theorem count_deviation (T : Finset I) (a : 0 ≤ p) (b : p ≤ 1) (u : T.card*p ≤ m)
    (g : 0 < η) (v : η ≤ 1) :
    (chooseSet I p).prob (fun P => 2*η*m < |(P ∩ T).card - T.card*p|) ≤
      2*exp (-(η^2*m)) := by
  have h (P : Finset I) : ind (2*η*m < |(P ∩ T).card - T.card*p|) ≤
      tilt T p m η P + tilt T p m (-η) P := by
    unfold tilt
    by_cases e : 2*η*m < |(P ∩ T).card - T.card*p|
    · rw [ind_true e]
      rcases lt_abs.mp e with w|w
      · refine le_add_of_le_of_nonneg (one_le_exp_iff.mpr ?_) (exp_pos _).le
        linarith only [mul_le_mul_of_nonneg_left w.le g.le]
      refine le_add_of_nonneg_of_le (exp_pos _).le (one_le_exp_iff.mpr ?_)
      linarith only [mul_le_mul_of_nonneg_left w.le g.le]
    rw [ind_false e]
    positivity
  refine (Law.mono _ h).trans ?_
  rw [Law.add,two_mul]
  have i := tilt_mean T (-η) a b u (by rwa [abs_neg,abs_of_pos g])
  rw [neg_sq] at i
  exact add_le_add (tilt_mean T η a b u (by rwa [abs_of_pos g])) i

omit [Fintype I] [DecidableEq I] in
theorem fit_count {θ t x y : ℝ} (r : 0 < θ) (p : 0 < t) (l : t ≤ 1) (w : 10*η ≤ t*θ)
    (a : 0 ≤ m) (b : 1 ≤ η*m) (k : 2 ≤ t^2*θ*m)
    (h : |x-θ| ≤ η) (u : |y-x| ≤ η)
    (d : |(B.card:ℝ) - y*m| ≤ 2*η*m) : Fits B m θ t := by
  have z := mul_le_mul_of_nonneg_right w a
  have g : |θ*m-width B| ≤ 5*η*m := by
    unfold width
    rw [abs_le] at d h u ⊢
    constructor <;> linarith only [d,mul_le_mul_of_nonneg_right h.1 a,
      mul_le_mul_of_nonneg_right h.2 a,mul_le_mul_of_nonneg_right u.1 a,
      mul_le_mul_of_nonneg_right u.2 a,b]
  have j : θ*m ≤ 2*width B := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp g).2 p.le,
      (abs_le.mp g).2,z,mul_le_mul_of_nonneg_right l (mul_nonneg
        r.le a)]
  constructor
  · rw [show θ*m/width B - 1 = (θ*m-width B)/width B by rw [sub_div,div_self (width_pos B).ne'],abs_div,abs_of_pos (width_pos B),div_le_iff₀ (width_pos B)]
    exact g.trans (by linarith only [z,mul_le_mul_of_nonneg_left j p.le])
  rw [div_le_iff₀ (width_pos B)]
  linarith only [mul_le_mul_of_nonneg_left j (sq_nonneg t),k]

open Gap Gap.Wind Pulse MarkedCurrent
variable {s t θ : ℝ} {n r : ℕ}

theorem population_image (s : ℝ) (n r : ℕ) (ω : Ω) :
    population (physical s n ω) r =
      (populationSet (physical s n ω) r).card/V n := by
  rw [population,uniform_E,vol_eq,← sum_ind]
  simp only [populationSet,mem_filter,mem_univ,true_and]

theorem conditional_fit (s : ℝ) (r : ℕ) (a : 0 ≤ m) (b : m/V n ≤ 1)
    (t₀ : 0 < t) (t₁ : t ≤ 1) (v : 0 < θ) (g : 0 < η) (l : η ≤ 1)
    (w : 10*η ≤ t*θ) (u : 1 ≤ η*m) (k : 2 ≤ t^2*θ*m)
    (h : |Nm s n/V n-θ| ≤ η) (ω : Ω) :
    (chooseSet (Point 3 n) (m/V n)).E (fun P => missFit s n r m θ t P ω) ≤
      2*exp (-(η^2*m)) + (1/η^2)*drift s n r ω^2 := by
  let H := populationSet (physical s n ω) r
  have e : H.card * (m/V n) = population (physical s n ω) r*m := by
    rw [population_image]
    unfold H
    ring
  have j : H.card * (m/V n) ≤ m := by
    rw [e]
    exact mul_le_of_le_one_left a (Law.prob_mem (uniform (Point 3 n))
      (fun x => Long (physical s n ω) x r)).2
  have z := count_deviation H (div_nonneg a (V_pos _).le) b j g l
  refine le_trans ?_ (add_le_add z le_rfl)
  rw [Law.prob,← Law.const (chooseSet (Point 3 n) (m/V n)) ((1/η^2)*_),← Law.add]
  apply Law.mono
  intro P
  have q := (ind_mem (2*η*m < |(P ∩ H).card - H.card*(m/V n)|)).1
  by_cases y : |drift s n r ω| ≤ η
  · by_cases x : 2*η*m < |(P ∩ H).card - H.card*(m/V n)|
    · rw [ind_true x]
      exact (ind_mem _).2.trans (le_add_of_nonneg_right (by positivity))
    have d := not_lt.mp x
    rw [e] at d
    have o := fit_count (B := P ∩ H) v t₀ t₁ w a u k h y d
    rw [missFit,ind_false (not_not.mpr o)]
    exact add_nonneg q (by positivity)
  refine (ind_mem _).2.trans (le_add_of_nonneg_of_le q ?_)
  rw [one_div,← div_eq_inv_mul,one_le_div (by positivity)]
  simpa only [sq_abs] using pow_le_pow_left₀ g.le (not_le.mp y).le 2

end Coarse
end Marks

end PD3
