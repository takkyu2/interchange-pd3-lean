module

public import PD3.CoarseIncidence
public import PD3.PricePoisson
public import PD3.BernConcentration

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

open Gap Gap.Wind Pin Pulse TraceArc MarkedCurrent PD3.Dyadic VectorOrder
variable {s ρ : ℝ} {n r k Q q₀ : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {P : Finset (Point 3 n)} {x : I → Point 3 n} {c : Bool}

open Gap.Conduct MeshLift
variable {L : ℝ}

open Gap.Sync.Price
variable {H Y : Ω → ℝ}

theorem score_integral (K θ t : ℝ)
    (h : Integrable H (law 3 s)) (y : Integrable Y (law 3 s))
    (z : Integrable (fun ω => H ω * Y ω) (law 3 s))
    (a : Integrable (fun ω => H ω ^ 2) (law 3 s))
    (b : Integrable (fun ω => (Y ω - K)^2) (law 3 s)) :
    (∫ ω, score K t (θ * H ω) (Y ω) ∂law 3 s) =
      θ*((∫ ω, H ω*Y ω ∂law 3 s) - K*(∫ ω, H ω ∂law 3 s)) -
      K*((∫ ω, Y ω ∂law 3 s) - K) -
      t*(θ^2*(∫ ω, H ω^2 ∂law 3 s)+1) - (∫ ω, (Y ω-K)^2 ∂law 3 s)/8 := by
  have e (ω) : score K t (θ * H ω) (Y ω) =
      θ*(H ω*Y ω - K*H ω) - K*(Y ω-K) - t*(θ^2*H ω^2+1) - (Y ω-K)^2/8 := by
    rw [score]
    ring
  have i := (z.sub (h.const_mul K)).const_mul θ
  have j := (y.sub (integrable_const K)).const_mul K
  have k := ((a.const_mul (θ^2)).add (integrable_const 1)).const_mul t
  simp_rw [e]
  erw [integral_sub ((i.sub j).sub k) (b.div_const 8),integral_sub' (i.sub j) k,
    integral_sub' i j,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub' z (h.const_mul K),integral_sub' y (integrable_const K),
    integral_add' (a.const_mul (θ^2)) (integrable_const 1),integral_div]
  simp only [integral_const,probReal_univ,one_smul,integral_const_mul]

theorem first_unpaid (s : ℝ) (P : Finset (Point 3 n)) (m θ : ℝ) (ω : Ω) :
    θ*m*unpaid s n false P ω = θ*((m/V n)*actualNet s 0 P ω) := by
  change θ*m*axisNet s n P 0 ω = _
  rw [axisNet_eq]
  ring

theorem two_from_four (h : Measurable H)
    (a : Integrable (fun ω => H ω ^ 4) (law 3 s)) : MemLp H 2 (law 3 s) := by
  have j : Integrable (fun ω => (H ω ^ 2)^2) (law 3 s) := by simpa only [← pow_mul] using a
  exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
    (((memLp_two_iff_integrable_sq (h.pow_const 2).aestronglyMeasurable).mpr j).integrable
      (by norm_num))

def momentAt (s : ℝ) (n : ℕ) (c : Bool) (m : ℝ) (j k : ℕ) :=
  (chooseSet (Point 3 n) (m/V n)).E fun P =>
    ∫ ω, (m * unpaid s n c P ω)^j * observed s n c P ω^k ∂law 3 s

def lossAt (s : ℝ) (n : ℕ) (c : Bool) (m K : ℝ) :=
  (chooseSet (Point 3 n) (m/V n)).E fun P =>
    ∫ ω, (observed s n c P ω - K)^2 ∂law 3 s

theorem lossAt_nn (s : ℝ) (n : ℕ) (c : Bool) (m K : ℝ) :
    0 ≤ lossAt s n c m K :=
  Law.nonneg_E _ fun _ => integral_nonneg fun _ => sq_nonneg _

theorem bias_eq (hs : 0 < s) (n : ℕ) (c : Bool) (m θ t K : ℝ) :
    bias s n c m θ t K =
      θ*(momentAt s n c m 1 1 - K*momentAt s n c m 1 0) -
      K*(momentAt s n c m 0 1 - K) -
      t*(θ^2*momentAt s n c m 2 0+1) - lossAt s n c m K/8 := by
  have d (P : Finset (Point 3 n)) :=
    two_from_four (unpaid_meas s n c P) (input_four hs P c).1
  have e (P : Finset (Point 3 n)) :=
    two_from_four (observed_meas s n c P) (input_four hs P c).2.1
  have u (P : Finset (Point 3 n)) :=
    score_integral K θ t ((d P).const_mul m |>.integrable (by norm_num))
      ((e P).integrable (by norm_num)) (((d P).const_mul m).integrable_mul (e P))
      (((d P).const_mul m).integrable_sq) (((e P).sub (memLp_const K)).integrable_sq)
  have k := congrArg (chooseSet (Point 3 n) (m/V n)).E (funext u)
  simp only [Law.sub,Law.const_mul,Law.add,Law.const,
    div_eq_mul_inv,Law.mul_const] at k
  simp only [bias,statistic,momentAt,pow_zero,pow_one,one_mul,mul_one,lossAt,div_eq_mul_inv]
  simp_rw [mul_assoc θ m]
  exact k

theorem momentAt_first (s : ℝ) (n : ℕ) (m : ℝ) (j k : ℕ) :
    momentAt s n false m j k = testMoment s (m/V n) n j k := by
  have u (P : Finset (Point 3 n)) (ω : Ω) :
      m*unpaid s n false P ω = m/V n*actualNet s 0 P ω := by
    simpa only [one_mul] using first_unpaid s P m 1 ω
  simp only [momentAt,observed_axis,u,testMoment]

theorem mean_first (hs : 0 < s) (n : ℕ) (m : ℝ) :
    momentAt s n false m 0 1 = Pin.mean s (m/V n) n 0 := by
  rw [← bern_mean hs]
  simp only [momentAt,observed_axis,pow_zero,pow_one,one_mul,bernMoment]
  exact Law.congr _ fun P => by simp only [costPower,pow_one]

theorem loss_first (s : ℝ) (n : ℕ) (m K : ℝ) :
    lossAt s n false m K = bernLoss s (m/V n) n K := by
  simp only [lossAt,observed_axis,bernLoss]

end Coarse
end Marks

end PD3
