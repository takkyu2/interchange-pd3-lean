module

public import PD3.PortLinear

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

open Real Abel
variable {v : ℕ → ℝ} {s r₀ K : ℝ} {n : ℕ}

theorem multiple_bound (h : regular v) (h0 : v 0 = 0) (hp : ∀ i, 0 ≤ v i)
    (k : 0 < K) (b : ∀ i : ℕ, v i ≤ K*i) (w : 0 < n) {m : ℕ} (a : 1 < m)
    (u : 0 < A) (l : A ≤ geometric v (m*n)) :
    A/2 ≤ 2*K/m + (4*m:ℝ)*(v n/n) := by
  have j : 1 < m*n := a.trans_le (Nat.le_mul_of_pos_right m w)
  have p : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have t : 1/2 ≤ Abel.mesh (m*n) := by
    have e : (2:ℝ) ≤ (m*n:ℕ) := by exact_mod_cast j
    rw [Abel.mesh,le_sub_comm,div_le_iff₀ (by linarith : (0:ℝ) < (m*n:ℕ))]
    linarith
  have c : 0 ≤ 2*v n/(n:ℝ)^2 := div_nonneg (mul_nonneg (by norm_num) (hp n)) (by positivity)
  have y := parabola h h0 hp c (divide_period h hp k b w) (mesh_mem j)
  rw [shift_geometric h h0 hp j,
    show 1-Abel.mesh (m*n) = 1/((m:ℝ)*n) by unfold Abel.mesh; push_cast; ring] at y
  rw [div_eq_mul_one_div A]
  exact ((mul_le_mul l t (by norm_num) (u.le.trans l)).trans y).trans_eq (by field_simp; ring)

theorem positive_linear (h : regular v) (h0 : v 0 = 0) (hp : ∀ i, 0 ≤ v i)
    (k : 0 < K) (b : ∀ i : ℕ, v i ≤ K*i)
    (a : 0 < A) (t : ∀ᶠ i in atTop, A ≤ geometric v i) :
    ∃ D : ℝ, 0 < D ∧ ∀ i : ℕ, D*i ≤ v i := by
  obtain ⟨N,c⟩ := eventually_atTop.mp t
  obtain ⟨m,e,w,p⟩ := ((eventually_ge_atTop N).and ((eventually_gt_atTop 1).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*K/A))))).exists
  have z : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨A/(16*m),by positivity,fun i => ?_⟩
  rcases eq_or_ne i 0 with rfl|hi
  · simp [h0]
  have i₀ := Nat.pos_of_ne_zero hi
  have b₁ := multiple_bound h h0 hp k b i₀ w a (c _ (e.trans (Nat.le_mul_of_pos_right m i₀)))
  have y : 2*K/m ≤ A/4 := by
    rw [div_le_iff₀ z]
    linarith only [(div_le_iff₀ a).mp p]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have j : A ≤ 16*m*(v i/i) := by linarith only [y,b₁]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < i)] at j
  linarith

theorem diffusive_variance :
    ∀ᶠ s : ℝ in atTop, 0 < theta 3 s ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j : ℕ, c*j ≤ varInfinite s j ∧ varInfinite s j ≤ C*j := by
  filter_upwards [two_scales,upper_scales,eventually_gt_atTop 0] with s g f hs
  obtain ⟨a,ha,_,_,_,y⟩ := g
  obtain ⟨b,hb,_,_,_,z⟩ := f
  have h := raw_variation hs
  have w := raw_zero s
  have u := raw_nonneg s
  obtain ⟨D,d,e⟩ := bounded_linear h w u hb z
  obtain ⟨B,t,r⟩ := positive_linear h w u d e ha y
  have p : 0 < theta 3 s := by
    by_contra! l
    have z : (law 3 s).real (infiniteOrigin s) = 0 := le_antisymm l measureReal_nonneg
    have b := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp z
    have i := r 1
    rw [rawSecond,Measure.restrict_eq_zero.mpr b,integral_zero_measure,Nat.cast_one,mul_one] at i
    exact t.not_ge i
  refine ⟨p,B/theta 3 s,D/theta 3 s,by positivity,by positivity,fun j => ?_⟩
  rw [var_eq hs,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact ⟨div_le_div_of_nonneg_right (r j) p.le,div_le_div_of_nonneg_right (e j) p.le⟩

end Conduct
end Gap

end PD3
