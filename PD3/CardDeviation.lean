module

public import PD3.SamplingLaw
public import PD3.BatchNoise

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3

namespace Marks
variable {X : Type} [Fintype X] [DecidableEq X] {P Q : Finset X}
  {F : Finset X → ℝ} {A B : ℝ}

variable {p : ℝ} {m : ℕ}

theorem bern_count (X : Type) [Fintype X] [DecidableEq X] (hp : 0 ≤ p) (h : p ≤ 1) :
    (chooseSet X p).E (fun P => (P.card:ℝ)) = vol X*p := by
  simp_rw [← sum_ind]
  rw [Law.sum _ _ (fun x P => ind (x ∈ P))]
  have e (x : X) : (chooseSet X p).E (fun P => ind (x ∈ P)) = p := choose_mem hp h x
  simp only [e,sum_const,nsmul_eq_mul,card_univ,vol]

theorem bern_second (X : Type) [Fintype X] [DecidableEq X] (hp : 0 ≤ p) (h : p ≤ 1) :
    (chooseSet X p).E (fun P => (P.card:ℝ)^2) ≤ vol X*p*(vol X*p+1) := by
  let μ := chooseSet X p
  have t (P : Finset X) : (P.card:ℝ)^2 = ∑ x, ind (x ∈ P) * P.card := by
    rw [← sum_mul,sum_ind,pow_two]
  simp_rw [t]
  rw [Law.sum μ univ (fun x P => ind (x ∈ P) * P.card)]
  refine (sum_le_sum (g := fun _ => p*(vol X*p+1)) fun x _ => ?_).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul,vol,mul_assoc])
  rw [choose_force hp h x (fun P => (P.card:ℝ))]
  apply mul_le_mul_of_nonneg_left _ hp
  have u : μ.E (fun P => (P.card:ℝ) + 1) = vol X*p+1 := by
    unfold μ
    rw [Law.add,Law.const,bern_count X hp h]
  refine le_trans (μ.mono fun P => ?_) u.le
  exact_mod_cast card_insert_le x P

theorem bern_deviation (X : Type) [Fintype X] [DecidableEq X] (hp : 0 ≤ p) (h : p ≤ 1)
    (e : vol X*p = m) :
    (chooseSet X p).E (fun P => |(P.card:ℝ)-m|) ≤ (m:ℝ)*noise m := by
  have z : (m:ℝ)*noise m = Real.sqrt m := by
    rw [noise,Real.sqrt_div (by norm_num),Real.sqrt_one]
    by_cases b : m = 0
    · simp [b]
    rw [mul_one_div, div_eq_iff (by positivity),Real.mul_self_sqrt (by positivity)]
  rw [z]
  apply Real.le_sqrt_of_sq_le
  refine (Gap.Probe.mean_sq _ _).trans ?_
  simp only [sq_abs,sub_sq,Law.add,Law.sub,Law.mul_const,Law.const_mul,Law.const,
    bern_count X hp h,e]
  have l := bern_second X hp h
  rw [e] at l
  linarith

variable [Nonempty X]

theorem compare_pins (hm : 0 < m) (hm' : (m:ℝ) ≤ vol X)
    (a : DeleteBound F A) (b : ∀ R, 0 ≤ F R ∧ F R ≤ A) :
    |(chooseSet X (m/vol X)).E F - (batch (Fin m) X).E (fun x => F (pins x))| ≤
      2*A*(noise m + m^2/vol X) := by
  have v := vol_pos X
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have t : m ≤ (univ : Finset X).card := by
    rw [card_univ]; unfold vol at hm'; exact_mod_cast hm'
  obtain ⟨Q,_,q⟩ := exists_subset_card_eq t
  have i := orbit_concentration (chooseSet X (m/vol X)) id (bern_orbit _ F) a b Q
  have j := orbit_concentration (batch (Fin m) X) pins (batch_orbit m F) a b Q
  simp only [id_eq,q] at i j
  have nn := (b Q).1.trans (b Q).2
  have c := bern_deviation X (p := m/vol X) (m := m) (by positivity)
    ((div_le_one v).mpr hm') (mul_div_cancel₀ _ v.ne')
  apply le_of_mul_le_mul_left _ h
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (orbitMean F Q) _) h.le).trans ?_
  rw [mul_add,abs_sub_comm (orbitMean F Q)]
  exact (add_le_add (i.trans (mul_le_mul_of_nonneg_left c (by positivity)))
    (j.trans (mul_le_mul_of_nonneg_left (batch_deviation m) (by positivity)))).trans_eq (by ring)



end Marks

end PD3
