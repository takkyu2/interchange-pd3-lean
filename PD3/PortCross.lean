module

public import PD3.PortHighNet
public import PD3.ConductMean
public import PD3.CountSlow

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Current MeshLift Wind Marks
set_option synthInstance.maxSize 512
variable {s ρ t L₀ D₀ : ℝ} {n e : ℕ} {P : Finset (Point 3 n)} {ω : Ω}

def omittedEnergy (s : ℝ) (P : Finset (Point 3 n)) (ω : Ω) :=
  actualScatter s 0 P ω / V n - Pin.quad s n 0 ω (P.image Subtype.val)

theorem omitted_eq (s : ℝ) (P : Finset (Point 3 n)) (ω : Ω) :
    omittedEnergy s P ω =
      cycleSquares (physical s n ω) P (fun x => (lift s n ω x.val 0:ℝ)) / V n := by
  rw [omittedEnergy,Pin.fixed_quad,actualScatter,scatter,add_div,add_sub_cancel_right]

theorem omitted_int (hs : 0 < s) (P : Finset (Point 3 n)) :
    Integrable (omittedEnergy s P) (law 3 s) :=
  ((scatter_limit hs 0 P).1.div_const _).sub (Pin.quad_int hs n 0 _)

theorem cross_total (s : ℝ) (P : Finset (Point 3 n)) (ω : Ω) :
    actualNet s 0 P ω / V n ≤ windCount s n ω * omittedEnergy s P ω := by
  let π := physical s n ω
  let f := fun x : Point 3 n => (lift s n ω x.val 0:ℝ)
  let z := fun C => ∑ x ∈ C, f x
  let g := fun C => ind (z C ≠ 0)
  have e (C) : g C * z C = z C := by by_cases b : z C = 0 <;> simp [g,b]
  have i (C) : g C ^ 2 = g C := by by_cases b : z C = 0 <;> simp [g,b]
  have y := sum_mul_sq_le_sq_mul_sq (internal π P) g z
  simp only [e,i] at y
  have l : (∑ C ∈ internal π P, g C) ≤ windCount s n ω := by
    rw [windCount,← physical_loops,sum_image (image_injective Subtype.val_injective).injOn]
    refine (sum_le_sum_of_subset_of_nonneg
      (show internal π P ⊆ internal π ∅ by rw [internal_void π P]; exact filter_subset ..)
      (fun _ _ _ => (ind_mem _).1)).trans_eq ?_
    refine sum_congr rfl fun C _ => ?_
    rw [D,sum_image Subtype.val_injective.injOn,Finset.sum_apply]
    simp only [z,f,← Int.cast_sum,Int.cast_ne_zero]
  rw [omitted_eq,← mul_div_assoc,actualNet,netValue,← internal_sum]
  exact div_le_div_of_nonneg_right (y.trans (mul_le_mul_of_nonneg_right l
    (sum_nonneg fun _ _ => sq_nonneg _))) (V_pos n).le

theorem trade {x y z : ℝ} (h : x ≤ y*z) (u : 0 ≤ z) (b : 0 ≤ y) (l : 0 ≤ L₀)
    (d : 0 < D₀) :
    L₀*x ≤ L₀*(D₀*L₀)^2*z + (x^2+y)/D₀ := by
  rcases le_total y ((D₀*L₀)^2) with f|f
  · rw [mul_assoc L₀ _ z]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right f u)) l) (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ d]
  nlinarith only [f,sq_nonneg (x-D₀*L₀),sq_nonneg x,sq_nonneg (D₀*L₀)]


theorem omitted_mean (hs : 0 < s) (ρ : ℝ) (n : ℕ) :
    ((chooseSet (Point 3 n) ρ).E fun P => ∫ ω, omittedEnergy s P ω ∂law 3 s) =
      markedFlux s ρ n - Pin.mean s ρ n 0 := by
  let μ := chooseSet (Point 3 n) ρ
  have a (P : Finset (Point 3 n)) :
      (∫ ω, omittedEnergy s P ω ∂law 3 s) =
      Pin.flux s P - ∫ ω, Pin.quad s n 0 ω (P.image Subtype.val) ∂law 3 s := by
    unfold omittedEnergy Pin.flux
    rw [integral_sub ((scatter_limit hs 0 P).1.div_const _) (Pin.quad_int hs n 0 _),integral_div]
  simp_rw [a]
  rw [Law.sub]
  congr 1
  change _ = ∫ ω, ∑ P, μ.mass P * Pin.quad s n 0 ω (P.image Subtype.val) ∂law 3 s
  rw [integral_finsetSum _ (fun P _ => (Pin.quad_int hs n 0 (P.image Subtype.val)).const_mul (μ.mass P))]
  simp only [integral_const_mul]
  rfl

theorem fixed_trade (hs : 0 < s) (l : 0 ≤ L₀) (d : 0 < D₀)
    (P : Finset (Point 3 n)) :
    L₀ * ((∫ ω, actualNet s 0 P ω ∂law 3 s)/V n) ≤
      L₀*(D₀*L₀)^2*(∫ ω, omittedEnergy s P ω ∂law 3 s) +
      ((∫ ω, actualNet s 0 P ω ^ 2 ∂law 3 s)/V n^2 + ∫ ω, windCount s n ω ∂law 3 s)/D₀ := by
  have i : Integrable (actualNet s 0 P) (law 3 s) := by
    simpa only [pow_one] using (net_limit hs 0 P 1).1
  have k : Integrable (fun x => actualNet s 0 P x ^ 2 / V n ^ 2 + windCount s n x) (law 3 s) :=
    ((net_limit hs 0 P 2).1.div_const (V n^2)).add (windCount_int s n)
  have e := (omitted_int hs P).const_mul (L₀*(D₀*L₀)^2)
  rw [← integral_div,← integral_const_mul,← integral_const_mul,← integral_div,
    ← integral_add ((net_limit hs 0 P 2).1.div_const _) (windCount_int s n),
    ← integral_div,← integral_add e (k.div_const D₀)]
  refine integral_mono ((i.div_const (V n)).const_mul L₀) (e.add (k.div_const D₀)) (fun ω => ?_)
  rw [← div_pow]
  exact trade (cross_total s P ω) (sub_nonneg.mpr (Pin.fixed_le ..))
    (windCount_bounds ..).1 l d



theorem mean_trade (hs : 0 < s) (l : 0 ≤ L₀) (d : 0 < D₀)
    (h : ∀ P : Finset (Point 3 n), (∫ ω, actualNet s 0 P ω ^ 2 ∂law 3 s)/V n^2 +
        (∫ ω, windCount s n ω ∂law 3 s) ≤ D₀) (ρ : ℝ) :
    L₀ * (netMean s ρ n 0 / V n) ≤
      L₀*(D₀*L₀)^2*(markedFlux s ρ n - Pin.mean s ρ n 0) + 1 := by
  let μ := chooseSet (Point 3 n) ρ
  rw [← omitted_mean hs,netMean,div_eq_mul_inv,← Law.mul_const,← Law.const_mul,
    ← Law.const_mul,← μ.const 1,← Law.add]
  refine μ.mono fun P => ?_
  rw [← div_eq_mul_inv]
  exact (fixed_trade hs l d P).trans (add_le_add le_rfl ((div_le_one d).mpr (h P)))


end Conduct
end Gap

end PD3
