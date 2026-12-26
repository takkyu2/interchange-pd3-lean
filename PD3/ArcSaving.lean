module

public import PD3.SimplePrice

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Pulse MarkedCurrent
namespace TraceArc
variable {s a ε : ℝ} {n h r t : ℕ} {ω : Ω}
/-- The price of passing from the first moment to any fixed power can
be paid solely by the exponential moment of the one-step maximum. -/
theorem peak_cut {k m : ℕ} (q : 0 < k) (a₀ : 1 ≤ a)
    {y f : ℝ} (z : 0 ≤ y) (p : 0 ≤ f) (h : f ≤ y) :
    f^k ≤ a * f + y^(k+k*m)/a^m := by
  have u : 0 < a := by linarith
  have g := pow_le_pow_left₀ p h k
  by_cases b : y^k ≤ a
  · have t : f^(k-1) ≤ a := by
      rcases le_total f 1 with e|e
      · exact (pow_le_one₀ p e).trans a₀
      exact (pow_le_pow_right₀ e (Nat.sub_le _ _)).trans (g.trans b)
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact (show f^k = f^(k-1)*f by rw [← pow_succ,Nat.sub_add_cancel q]).le.trans
      (mul_le_mul_of_nonneg_right t p)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ (by positivity),pow_add,pow_mul _ k m]
  exact mul_le_mul g (pow_le_pow_left₀ u.le (le_of_not_ge b) m)
    (pow_nonneg u.le _) (pow_nonneg z _)

theorem above {k m : ℕ} (hs : 0 < s) (q : 0 < k) (a₀ : 1 ≤ a) (n : ℕ)
    (h : (∫ ω, maximum s n 0 ω / V n ∂law 3 s) ≤ 22/a^2) (u : V n ≤ a^m)
    (j : (k+k*(m+2)).factorial*expBound s ≤ a) :
    (∫ ω, (maximum s n 0 ω / V n)^k ∂law 3 s) ≤ 23/a := by
  let ℓ := k+k*(m+2)
  have av : 0 < a := by linarith
  have i : Integrable (fun ω => maximum s n 0 ω / V n) (law 3 s) := by
    simpa only [pow_one] using max_int hs n 0 1
  have y := i.const_mul a
  obtain ⟨p,b⟩ := peak_moment hs n 0 ℓ
  have w := p.div_const (a^(m+2))
  have e (ω : Ω) := peak_cut (m := m+2) q a₀ (peak_nonneg s n 0 ω)
    (max_bounds s n 0 ω).1 (max_bounds s n 0 ω).2
  have d := integral_mono (max_int hs n 0 k) (y.add w) e
  simp only [Pi.add_apply] at d
  rw [integral_add y w,integral_const_mul,integral_div (a^(m+2))] at d
  have l : ℓ.factorial*expBound s ≤ a := j
  have f : (ℓ.factorial:ℝ)*(V n * expBound s) ≤ a*a^m := by
    rw [mul_comm (V n),← mul_assoc]
    exact mul_le_mul l u (V_pos n).le av.le
  refine d.trans ((add_le_add (mul_le_mul_of_nonneg_left h av.le) (div_le_div_of_nonneg_right
    (b.trans f) (by positivity))).trans_eq ?_)
  field_simp
  ring

theorem chosen :
    ∃ (z : ℕ → ℝ) (D : ℕ), 0 < D ∧ Tendsto z atTop atTop ∧
      ∀ᶠ s : ℝ in atTop, ∀ᶠ n in atTop, V n ≤ z n ^ D ∧
        (∫ ω, maximum s n 0 ω / V n ∂law 3 s) ≤ 22 / z n ^ 2 := by
  obtain ⟨B,b,x,y,_⟩ := MarkedCurrent.grid 0
  let W := 12+5*period B
  obtain ⟨C,c,i,z,f⟩ := MarkedCurrent.grid (2^W)
  have w : 12 ≤ W := Nat.le_add_right ..
  let M := 4*(16*W)
  let D := C*(8*M+8)
  have h : 0 < D := Nat.mul_pos (by omega) (by omega)
  have t : Tendsto (slow C M) atTop atTop := slow_top (by omega) (by unfold M; omega)
  refine ⟨fun n => Real.sqrt (slow C M n),2*D,by positivity,Real.tendsto_sqrt_atTop.comp t,?_⟩
  filter_upwards [envelope b x y c i z w (Nat.le_add_left ..) f] with s hs
  filter_upwards [hs] with n hv
  rw [pow_mul,Real.sq_sqrt (by unfold slow; positivity)]
  exact hv

end TraceArc

theorem arc_saving :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, 0 < k →
      Tendsto (fun n => V n * (∫ ω, (TraceArc.maximum s n 0 ω / V n)^k ∂law 3 s)^(D+1))
        atTop (𝓝 0) := by
  obtain ⟨z,D,h,l,v⟩ := TraceArc.chosen
  refine ⟨D,h,?_⟩
  filter_upwards [v,eventually_gt_atTop 0] with s u sp
  intro k q
  have p (n) : 0 ≤ (∫ ω, (TraceArc.maximum s n 0 ω / V n)^k ∂law 3 s) :=
    integral_nonneg fun _ => pow_nonneg (TraceArc.max_bounds ..).1 _
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (V_pos n).le (pow_nonneg (p n) _)) ?_ (l.const_div_atTop (23^(D+1)))
  filter_upwards [u,l.eventually (eventually_ge_atTop 1),
    l.eventually (eventually_ge_atTop ((k+k*(D+2)).factorial*expBound s))] with n a b e
  have f := TraceArc.above sp q b n a.2 a.1 e
  refine (mul_le_mul a.1 (pow_le_pow_left₀ (p n) f _)
    (pow_nonneg (p n) _) (by positivity)).trans_eq ?_
  rw [div_pow,pow_succ (z n)]
  field_simp

end PD3
