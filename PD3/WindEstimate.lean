module

public import PD3.Decode
public import PD3.Net

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Two Pulse
namespace MarkedCurrent

variable {s A : ℝ} {n r t : ℕ} {ω : Ω}

theorem state_integrable (s : ℝ) (n : ℕ) (F : State n → ℝ) :
    Integrable (fun ω => F (physical s n ω)) (law 3 s) := by
  have a := integrable_finsetSum univ (fun σ _ => (state_int s n σ).mul_const (F σ))
  simpa [ind] using a

def balance (s : ℝ) (n r t : ℕ) (A : ℝ) (ω : Ω) :=
  residual (decode n A) r (physical s n ω) +
    3*(longFraction n (box s n ω) t - longFraction n (box s n ω) (2*r))

theorem balance_unit (u : t ≤ r) (a : 0 < A) (s : ℝ) (n : ℕ) (ω : Ω) :
    -4 ≤ balance s n r t A ω :=
  (residual_floor _ _ (decode_unit n a) r).trans (le_add_of_nonneg_right (mul_nonneg
    (by norm_num) (sub_nonneg.mpr (longFraction_mono s n ω (by omega)))))

theorem account (u : t ≤ r) (a : 0 < A) (b : 2*A < side n) (c : (t:ℝ)*A < side n)
    (s : ℝ) (k : ℕ) (ω : Ω) :
    Phi s n ω / V n ≤ A^2 * balance s n r t A ω + 5 * peak s n 0 ω ^ (2+k) / A^k := by
  have p := peak_nonneg s n 0 ω
  by_cases z : peak s n 0 ω ≤ A
  · have e := residual_estimate _ _ (decode_unit n a) u (no_short_drift b c z)
    rw [read_square b z,population_eq,population_eq] at e
    have q : 0 ≤ Phi s n ω / V n / A^2 :=
      div_nonneg (div_nonneg (Phi_nonneg ..) (V_pos n).le) (sq_nonneg _)
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_comm,← div_le_iff₀ (by positivity : 0 < A^2)]
    unfold balance
    linarith only [e,q]
  have y : A ≤ peak s n 0 ω := le_of_not_ge z
  have l := (div_le_iff₀ (V_pos n)).mpr
    ((Phi_bound s n ω).trans_eq (mul_comm ..))
  have w : 5 * peak s n 0 ω ^ 2 ≤ 5*peak s n 0 ω ^ (2+k)/A^k := by
    rw [le_div_iff₀ (by positivity),pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le y _) (by positivity)
  linarith only [l,w,pow_le_pow_left₀ a.le y 2,
    mul_le_mul_of_nonneg_left (balance_unit u a s n ω) (sq_nonneg A)]

def aggregate (s : ℝ) (n r t : ℕ) (ε : ℝ) :=
  8*((r:ℝ)+1)/V n + ε + 3*(torusTail 3 s t n - torusTail 3 s (2*r) n)

theorem mean_balance {ε : ℝ} (h : Exchange (spatialLaw s n) r ε) (a : 0 < A) (t : ℕ) :
    Integrable (balance s n r t A) (law 3 s) ∧
      (∫ ω, balance s n r t A ω ∂law 3 s) ≤ aggregate s n r t ε := by
  obtain ⟨i,ie⟩ := mass_expectation (dim := 3) s n t
  obtain ⟨j,je⟩ := mass_expectation (dim := 3) s n (2*r)
  have q := state_integrable s n (residual (decode n A) r)
  refine ⟨q.add ((i.sub' j).const_mul 3),?_⟩
  have g := exchange_residual h _ (decode_unit n a)
  rw [spatial_E,vol_eq] at g
  unfold balance aggregate
  rw [integral_add q ((i.sub' j).const_mul 3),integral_const_mul,integral_sub i j,ie,je]
  exact add_le_add g le_rfl

/-- Direct bound for the *whole* winding energy, via the true Poisson
clock, with an explicit penalty for decoding short individual steps. -/
theorem cost {ε : ℝ} (h : Exchange (spatialLaw s n) r ε) (hs : 0 < s) (u : t ≤ r)
    (a : 0 < A) (b : 2*A < side n) (c : (t:ℝ)*A < side n) (k : ℕ) :
    (∫ ω, Phi s n ω ∂law 3 s) / V n ≤ A^2 * aggregate s n r t ε +
      5 * ((2+k).factorial * (V n * expBound s)) / A^k := by
  obtain ⟨i,e⟩ := mean_balance h a t
  obtain ⟨j,f⟩ := peak_moment hs n 0 (2+k)
  have z := integral_mono ((Phi_integrable hs n).div_const (V n))
    ((i.const_mul (A^2)).add ((j.const_mul 5).div_const (A^k))) (account u a b c s k)
  simp only [Pi.add_apply,integral_div] at z
  rw [integral_add (i.const_mul _) ((j.const_mul _).div_const _),integral_const_mul,
    integral_div,integral_const_mul] at z
  exact z.trans (add_le_add (mul_le_mul_of_nonneg_left e (sq_nonneg _))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left f (by norm_num)) (by positivity)))

end MarkedCurrent

end PD3
