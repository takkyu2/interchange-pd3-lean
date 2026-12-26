module

public import PD3.FirstPower

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Grid Gap Gap.Canopy Pulse
namespace MarkedCurrent

variable {B W J n m r k : ℕ} {s d t a : ℝ}

/-- The price of passing from the first moment to any fixed power can
be paid solely by the exponential moment of the one-step maximum. -/
theorem higher_point {k m : ℕ} (q : 0 < k) (a₀ : 1 ≤ a)
    {y f : ℝ} (z : 0 ≤ y) (p : 0 ≤ f) (h : f ≤ y^2) :
    f^k ≤ a * f + y^(2*k+2*k*m)/a^m := by
  have u : 0 < a := by linarith
  have g := pow_le_pow_left₀ p h k
  rw [← pow_mul] at g
  by_cases b : y^(2*k) ≤ a
  · have t : f^(k-1) ≤ a := by
      rcases le_total f 1 with e|e
      · exact (pow_le_one₀ p e).trans a₀
      exact (pow_le_pow_right₀ e (Nat.sub_le _ _)).trans (g.trans b)
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact (show f^k = f^(k-1)*f by rw [← pow_succ,Nat.sub_add_cancel q]).le.trans
      (mul_le_mul_of_nonneg_right t p)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ (by positivity),pow_add,pow_mul _ (2*k) m]
  exact mul_le_mul g (pow_le_pow_left₀ u.le (le_of_not_ge b) m)
    (pow_nonneg u.le _) (pow_nonneg z _)

theorem higher {k m : ℕ} (hs : 0 < s) (q : 0 < k) (a₀ : 1 ≤ a) (n : ℕ)
    (h : (∫ ω, Phi s n ω ∂law 3 s) / V n ≤ 1 / a^3) (u : V n ≤ a^m)
    (j : 1+(2*k+2*k*(m+2)).factorial*expBound s ≤ a) :
    (∫ ω, (Phi s n ω / V n) ^ k ∂law 3 s) ≤ 1 / a := by
  let ℓ := 2*k+2*k*(m+2)
  have av : 0 < a := by linarith
  have vi := V_pos n
  have x : Integrable (fun ω => (Phi s n ω / V n)^k) (law 3 s) := by
    simp_rw [div_pow]
    exact (Phi_moments hs n k).div_const _
  have y := ((Phi_integrable hs n).div_const (V n)).const_mul a
  obtain ⟨p,b⟩ := peak_moment hs n 0 ℓ
  have w := p.div_const (a^(m+2))
  have e (ω : Ω) := higher_point (m := m+2) q a₀ (peak_nonneg s n 0 ω)
    (div_nonneg (Phi_nonneg s n ω) vi.le)
    ((div_le_iff₀ vi).mpr ((Phi_bound s n ω).trans_eq (mul_comm ..)))
  have d := integral_mono x (y.add w) e
  simp only [Pi.add_apply] at d
  rw [integral_add y w,integral_const_mul,integral_div,integral_div] at d
  have ep : 0 ≤ expBound s := by unfold expBound; positivity
  refine d.trans ((add_le_add (mul_le_mul_of_nonneg_left h av.le) (div_le_div_of_nonneg_right
    (b.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u ep) (Nat.cast_nonneg _)))
    (by positivity))).trans ?_)
  have l : 1+ℓ.factorial*expBound s ≤ a := j
  refine le_trans ?_ ((div_le_div_of_nonneg_right l (sq_nonneg a)).trans_eq ?_)
  · apply le_of_eq
    field_simp
    ring
  field_simp

end MarkedCurrent

/-- Uniform positive power saving over ballistic size on the whole
winding sum. The exponent D and time threshold do not depend on k.
This is weaker than the desired diffusive bound. -/
theorem winding_saving :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, 0 < k →
      Tendsto (fun n => V n * (∫ ω, (Phi s n ω / V n)^k ∂law 3 s)^(D+1))
        atTop (𝓝 0) := by
  obtain ⟨z,D,h,l,v⟩ := MarkedCurrent.first_power
  refine ⟨D,h,?_⟩
  filter_upwards [v,eventually_gt_atTop 0] with s u sp
  intro k q
  have p (n) : 0 ≤ (∫ ω, (Phi s n ω / V n)^k ∂law 3 s) :=
    integral_nonneg fun _ => pow_nonneg (div_nonneg (Phi_nonneg ..) (V_pos n).le) _
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (V_pos n).le (pow_nonneg (p n) _)) ?_ (l.const_div_atTop 1)
  filter_upwards [u,l.eventually (eventually_ge_atTop 1),
    l.eventually (eventually_ge_atTop (1+(2*k+2*k*(D+2)).factorial*expBound s))] with n a b e
  have f := MarkedCurrent.higher sp q b n a.2 a.1 e
  refine (mul_le_mul a.1 (pow_le_pow_left₀ (p n) f _)
    (pow_nonneg (p n) _) (by positivity)).trans_eq ?_
  rw [div_pow,one_pow,pow_succ]
  field_simp

end PD3
