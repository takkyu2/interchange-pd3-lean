module

public import PD3.CoarseStatistic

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

theorem statistic_int (hs : 0 < s) (P : Finset (Point 3 n)) (c : Bool)
    (m θ K : ℝ) (p : 0 ≤ t) (l : t ≤ 1) :
    Integrable (statistic s n c m θ t K P) (law 3 s) :=
  ((memLp_two_iff_integrable_sq (statistic_meas ..).aestronglyMeasurable).mpr
    (statistic_sq hs P c m θ K p l).1).integrable (by norm_num)

theorem price_eval (hs : 0 < s) (P : Finset (Point 3 n)) (r : ℕ) (c : Bool)
    (m θ K L : ℝ) (p : 0 ≤ t) (l : t ≤ 1) :
    Integrable (protectedTest s n r c m θ t K L P) (law 3 s) ∧
    price s n r c m θ t K L P =
      (∫ ω, statistic s n c m θ t K P ω ∂law 3 s) +
      (∫ ω, statistic s n c m θ t K P ω ^ 2 ∂law 3 s)/L +
      L*(∫ ω, missFit s n r m θ t P ω ∂law 3 s) := by
  have h := statistic_int hs P c m θ K p l
  have j := (statistic_sq hs P c m θ K p l).1.div_const L
  have g := (missFit_int s n r m θ t P).const_mul L
  refine ⟨(h.add j).add g,?_⟩
  simp only [price,protectedTest]
  erw [integral_add (h.add j) g,integral_add' h j,integral_const_mul,integral_div]

theorem missFit_range (s : ℝ) (P : Finset (Point 3 n)) (r : ℕ) (m θ t : ℝ) :
    (∫ ω, missFit s n r m θ t P ω ∂law 3 s) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => (ind_mem _).1),?_⟩
  have h := integral_mono (missFit_int s n r m θ t P) (integrable_const (1:ℝ))
    (fun _ => (ind_mem _).2)
  simpa using h

theorem price_range (hs : 0 < s) (P : Finset (Point 3 n)) (r : ℕ)
    (a : 1 ≤ L) (p : 0 ≤ t) (l : t ≤ 1)
    (b : (∫ ω, statistic s n c m θ t K P ω ^ 2 ∂law 3 s) ≤ L) :
    |price s n r c m θ t K L P| ≤ 4*L := by
  let f := statistic s n c m θ t K P
  have u := statistic_int hs P c m θ K p l
  have v := (statistic_sq hs P c m θ K p l).1
  have d := integral_mono u.abs ((integrable_const (1:ℝ)).add v)
    (show (fun x => |f x|) ≤ (fun _ => (1:ℝ)) + (fun x => f x^2) from fun x =>
      show |f x| ≤ 1+f x^2 by nlinarith [sq_abs (f x),sq_nonneg (|f x|-1)])
  rw [integral_add' (integrable_const _) v,integral_const,probReal_univ,one_smul] at d
  have e := d.trans (add_le_add le_rfl b)
  have k := lt_of_lt_of_le zero_lt_one a
  have z := missFit_range s P r m θ t
  rw [(price_eval hs P r c m θ K L p l).2]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos k,abs_of_nonneg z.1]
  refine (add_le_add (abs_add_le ..) (mul_le_mul_of_nonneg_left z.2 k.le)).trans ?_
  rw [abs_of_nonneg (div_nonneg (integral_nonneg fun _ => sq_nonneg _) k.le)]
  have w := (abs_integral_le_integral_abs (μ := law 3 s) (f := f)).trans e
  exact (add_le_add (add_le_add w ((div_le_one k).mpr b)) le_rfl).trans (by linarith)

def bias (s : ℝ) (n : ℕ) (c : Bool) (m θ t K : ℝ) :=
  (chooseSet (Point 3 n) (m/V n)).E fun P =>
    ∫ ω, statistic s n c m θ t K P ω ∂law 3 s

def incidence (s : ℝ) (n r : ℕ) (m θ t : ℝ) :=
  (chooseSet (Point 3 n) (m/V n)).E fun P =>
    ∫ ω, missFit s n r m θ t P ω ∂law 3 s

theorem price_bound {W : ℝ} (hs : 0 < s) (r : ℕ)
    (a : 0 < L) (p : 0 ≤ t) (l : t ≤ 1)
    (b : ∀ P, (∫ ω, statistic s n c m θ t K P ω ^ 2 ∂law 3 s) ≤ W) :
    (chooseSet (Point 3 n) (m/V n)).E (price s n r c m θ t K L) ≤
      bias s n c m θ t K + W/L + L * incidence s n r m θ t := by
  unfold bias incidence
  rw [← Law.const_mul,← Law.const (chooseSet (Point 3 n) (m/V n)) (W/L),
    ← Law.add,← Law.add]
  refine Law.mono _ fun P => ?_
  rw [(price_eval hs P r c m θ K L p l).2]
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (b P) a.le)) le_rfl

end Coarse
end Marks

end PD3
