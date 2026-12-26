module

public import PD3.BernConcentration

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current MeshLift
namespace Marks
open Gap Gap.Wind Pin
set_option synthInstance.maxSize 512
variable {s K p : ℝ} {n d m : ℕ}

open Real
variable {M : ℕ} {Q : ℝ}

theorem last_budget (hp : p ∈ Set.Icc 0 1) (j : ℕ) :
    p*(1-p)^j*(j:ℝ) ≤ 1 ∧ p*(1-p)^j*(j:ℝ)*(p*j) ≤ 4 := by
  let y := p*j
  have a : 0 ≤ y := mul_nonneg hp.1 (Nat.cast_nonneg _)
  have b : (1-p)^j ≤ (exp y)⁻¹ := by
    rw [← exp_neg,show -y = j*(-p) by unfold y; ring,exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hp.2) (by linarith only [add_one_le_exp (-p)]) _
  have c : p*(1-p)^j*(j:ℝ) ≤ y/exp y := by
    rw [div_eq_mul_inv,mul_right_comm p]
    exact mul_le_mul_of_nonneg_left b a
  refine ⟨c.trans ((div_le_one (exp_pos _)).mpr (by linarith [add_one_le_exp y])),
    (mul_le_mul_of_nonneg_right c a).trans ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (exp_pos _)]
  have t : y/2 ≤ exp (y/2) := by linarith [add_one_le_exp (y/2)]
  have u := mul_self_le_mul_self (by positivity : 0 ≤ y/2) t
  rw [← exp_add,add_halves] at u
  linarith

theorem corr_cap (hp : p ∈ Set.Ioc 0 1) (q : 0 < Q) (b : V n/Q < (M:ℝ)+1)
    (s : ℝ) (ω : Ω) :
    0 ≤ corr s p n 0 ω ∧ corr s p n 0 ω ≤
      shortEnergy s n M ω + (4*Q*(1/(p*V n)))*Phi s n ω := by
  have a := hp.1
  have y := sub_nonneg.mpr hp.2
  have v := V_pos n
  have w : 0 ≤ 4*Q*(1/(p*V n)) := by positivity
  have c (C : Finset Loc) := energy_nonneg s n ω C
  unfold corr shortEnergy Phi
  refine ⟨sum_nonneg fun C _ => mul_nonneg (by positivity) (c C),?_⟩
  rw [sum_filter,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun C _ => ?_
  have z := last_budget ⟨a.le,hp.2⟩ C.card
  split
  · by_cases h : C.card ≤ M
    · rw [ite_eq_left h]
      exact le_add_of_le_of_nonneg (mul_le_of_le_one_left (c C) z.1) (mul_nonneg w (c C))
    rw [ite_eq_right h,zero_add]
    refine mul_le_mul_of_nonneg_right ?_ (c C)
    have t : V n/Q ≤ C.card := b.le.trans (by exact_mod_cast Nat.lt_of_not_ge h)
    have m : (0:ℝ) < p * (V n / Q) := by positivity
    apply le_of_mul_le_mul_right _ m
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t a.le)
      (by positivity)).trans (z.2.trans_eq ?_)
    field_simp
  split <;> exact add_nonneg (by first | apply c | exact le_rfl) (mul_nonneg w (c C))

def finiteAbel (s p : ℝ) (n : ℕ) := p^2 * Pin.averaged s p n 0 0

theorem equation_four_cap (hs : 0 < s) (hp : p ∈ Set.Ioc 0 1)
    (q : 0 < Q) (b : V n/Q < (M:ℝ)+1) :
    |Pin.mean s p n 0 - finiteAbel s p n| ≤
      (∫ ω, shortEnergy s n M ω ∂law 3 s) +
        (4*Q*(1/(p*V n))) * (∫ ω, Phi s n ω ∂law 3 s) := by
  have e : Pin.mean s p n 0 =
      finiteAbel s p n + ∫ ω, corr s p n 0 ω ∂law 3 s := by
    rw [equation_four hs ⟨hp.1.le,hp.2⟩,finiteAbel,Pin.averaged,mul_sum]
    simp only [mul_assoc,add_zero]
  have nn : 0 ≤ ∫ ω, corr s p n 0 ω ∂law 3 s :=
    integral_nonneg (fun ω => (corr_cap hp q b s ω).1)
  rw [e,add_sub_cancel_left,abs_of_nonneg nn,← integral_const_mul,
    ← integral_add (short_int hs ..) ((Phi_integrable hs n).const_mul _)]
  exact integral_mono (corr_int hs ..) ((short_int hs ..).add ((Phi_integrable hs n).const_mul _))
    (fun ω => (corr_cap hp q b s ω).2)



end Marks

end PD3
