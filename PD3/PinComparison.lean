module

public import PD3.QuadArcs

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open MeshLift Current Toth34.Route
set_option synthInstance.maxSize 512
variable {s p : ℝ} {n j : ℕ} {ω : Ω} {x : Point 3 n} {P : Finset (Point 3 n)}

def flux (s : ℝ) (P : Finset (Point 3 n)) :=
  (∫ ω, actualScatter s 0 P ω ∂law 3 s) / V n

theorem fixed_le (s : ℝ) (n : ℕ) (ω : Ω) (P : Finset (Point 3 n)) :
    quad s n 0 ω (P.image Subtype.val) ≤ actualScatter s 0 P ω / V n := by
  rw [fixed_quad,actualScatter,scatter]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))
    (V_pos n).le

theorem mean_le_flux (hs : 0 < s) (p : ℝ) (n : ℕ) :
    mean s p n 0 ≤ (chooseSet (Point 3 n) p).E (flux s) := by
  let μ := chooseSet (Point 3 n) p
  let f (P : Finset (Point 3 n)) ω := quad s n 0 ω (P.image Subtype.val)
  have z (P : Finset (Point 3 n)) : (∫ ω, f P ω ∂law 3 s) ≤ flux s P := by
    rw [flux,← integral_div]
    exact integral_mono (quad_int hs n 0 _) ((scatter_limit hs 0 P).1.div_const _)
      (fun ω => fixed_le s n ω P)
  refine le_trans (le_of_eq ?_) (μ.mono z)
  change (∫ ω, ∑ P, μ.mass P * f P ω ∂law 3 s) =
    ∑ P, μ.mass P * ∫ ω, f P ω ∂law 3 s
  rw [integral_finsetSum _ (fun P _ => (quad_int hs n 0 (P.image Subtype.val)).const_mul (μ.mass P))]
  simp only [integral_const_mul,f]

def crudeFlux (s : ℝ) (n : ℕ) :=
  2 * V n * ((Nat.factorial 2:ℝ) * (V n * expBound s))

theorem flux_crude (hs : 0 < s) (P : Finset (Point 3 n)) : flux s P ≤ crudeFlux s n := by
  have v := V_pos n
  have y (ω) : actualScatter s 0 P ω ≤ (2 * V n^2) * peak s n 0 ω ^ 2 := by
    have e : ∑ x : Point 3 n, |(lift s n ω x.val 0:ℝ)| ≤ V n * peak s n 0 ω := by
      have a := sum_le_card_nsmul univ (fun x : Point 3 n => |(lift s n ω x.val 0:ℝ)|)
        (peak s n 0 ω) (fun x _ => le_peak s n 0 ω x.property)
      rwa [nsmul_eq_mul,card_univ,Fintype.card_coe,size_eq] at a
    rw [mul_assoc,← mul_pow]
    exact (scatter_mass ..).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) e _) (by norm_num))
  obtain ⟨h,b⟩ := peak_moment hs n 0 2
  have a := integral_mono (scatter_limit hs 0 P).1 (h.const_mul (2*V n^2)) y
  rw [integral_const_mul] at a
  unfold flux crudeFlux
  rw [div_le_iff₀ v]
  exact a.trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq (by ring))

end Pin

end PD3
