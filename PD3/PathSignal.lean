module

public import PD3.PathLevy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks PD3.Normal
open scoped BoundedContinuousFunction
variable {s K θ : ℝ} {k n l : ℕ} {r : Fin l → Fin k} {u : Fin l → unitInterval}
  {ζ : Fin l → R3} {α : Fin k → ℝ} {β : ℝ}

open Stein Real
variable {G : Fin l → Fin l → ℝ} {p : ℕ → ℝ}

def frameQuad (p : Fin k → ℝ) (r : Fin l → Fin k) (u : Fin l → unitInterval)
    (G : Fin l → Fin l → ℝ) :=
  ∑ i, ∑ j, ((if r i = r j then p (r i) * min (u i : ℝ) (u j : ℝ) else 0) -
    p (r i) * (u i : ℝ) * (p (r j) * (u j : ℝ))) * G i j

def wave (θ : ℝ) (r : Fin l → Fin k) (u : Fin l → unitInterval)
    (G : Fin l → Fin l → ℝ) (α : Fin k → ℝ) (β : ℝ) (x : Fin k → ℝ) :=
  damp (frameQuad (profile θ x) r u G) * cos (phase α β x)

theorem frame_eq (p : ℕ → ℝ) :
    frameQuad (fun i => p i.val) r u G = pathQuad p (fun j => (r j).val) u G := by
  unfold frameQuad pathQuad pathKernel
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Fin.val_inj]
  ring

theorem wave_cont (t : 0 < θ) : Continuous (wave θ r u G α β) := by
  have m (x : Fin k → ℝ) : scale θ x ≠ 0 := (t.trans_le (scale_at θ x)).ne'
  have s : Continuous (scale (k := k) θ) := by unfold scale; fun_prop
  have h' (i j : Fin k) (v : ℝ) :
      (if i = j then v else 0) = (if i = j then 1 else 0) * v := by split <;> simp
  unfold wave damp frameQuad phase profile
  simp_rw [h' _ _ (_ / _ * _)]
  fun_prop

theorem wave_abs (x : Fin k → ℝ) : |wave θ r u G α β x| ≤ 1 := by
  rw [wave,abs_mul,abs_of_nonneg (damp_range _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (damp_range _).2).trans (abs_cos_le_one _)

theorem path_quad_nn (hK : 0 ≤ K) (x : ∀ i, 0 ≤ p i) (y : HasSum p 1)
    (j : Fin l → ℕ) (u : Fin l → unitInterval) (ζ : Fin l → R3) :
    0 ≤ pathQuad p j u (isotropic K ζ) := by
  have t := path_projection hK x y j u ζ 0
  rw [cos_zero,mul_one] at t
  have a : Real.exp (-pathQuad p j u (isotropic K ζ)/2) ≤ 1 := by
    unfold isotropic
    rw [← t]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    have b : ∀ᵐ w ∂wiener,
        ‖cos ((∑ i, scalar (ζ i) (bridge K p w (j i) (u i))) + 0)‖ ≤ 1 :=
      ae_of_all _ fun _ => by rw [norm_eq_abs]; exact abs_cos_le_one _
    simpa only [probReal_univ,mul_one,one_mul] using norm_integral_le_of_norm_le_const b
  linarith only [Real.exp_le_one_iff.mp a]


theorem path_expected (v : Ranked s) (t : 0 < theta 3 s) (hK : 0 ≤ K)
    (r : Fin l → Fin k) (u : Fin l → unitInterval) (ζ : Fin l → R3)
    (α : Fin k → ℝ) (β : ℝ) :
    Tendsto (fun n => ∫ ω, wave (theta 3 s) r u (isotropic K ζ) α β (shares s n ω k)
      ∂law 3 s) atTop (𝓝 (∫ z, read (oscTest r u ζ α β) (limiting (theta 3 s) K k z)
        ∂target)) := by
  let f := read (oscTest r u ζ α β)
  have a : Integrable (fun z => f (limiting (theta 3 s) K k z)) target := by
    refine (integrable_const (1:ℝ)).mono'
      (osc_cont.measurable.comp (limiting_measurable _ _ _)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [norm_eq_abs]
    exact read_bound osc_light _
  rw [target,integral_prod _ a]
  convert v k (bounded (wave (theta 3 s) r u (isotropic K ζ) α β)
    (wave_cont t) wave_abs) using 2 <;> try rfl
  symm
  refine integral_congr_ae (pd_mass.mono fun q y => ?_)
  change wave (theta 3 s) r u (isotropic K ζ) α β (fun i => theta 3 s * pd q i.val) = ∫ w, f (limiting (theta 3 s) K k (q,w)) ∂wiener
  rw [wave,damp,limit_profile t (pd_nonneg q) y,frame_eq,
    max_eq_left (path_quad_nn hK (pd_nonneg q) y _ _ _)]
  exact (path_projection hK (pd_nonneg q) y (fun j => (r j).val) u ζ
    (phase α β (fun i => theta 3 s * pd q i.val))).symm

end ArcRoot

end PD3
