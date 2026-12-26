module

public import PD3.LineWeight

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s : ℝ} {n r m k M : ℕ} {R : ℕ → ℕ} {u : ℕ → ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {ω : Ω}

/-- Batch average of the sum of squared incoming arc displacements.
The entries already contain the factor V⁻¹ᐟ². -/
def squareAt (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) (ω : Ω) :=
  (batch I (Point 3 n)).E (fun y => Z (liveSet s n ω r y) (entries s n ω y))

def markSquare (s : ℝ) (n r m : ℕ) :=
  ∫ ω, squareAt (Fin m) s n r ω ∂law 3 s

variable (I) in
theorem squareAt_eq (s : ℝ) (n r : ℕ) (ω : Ω) :
    squareAt I s n r ω = 2 * mixAt s n r (I := I) (fun _ _ => 1) ω - totalAt I s n r ω := by
  unfold mixAt
  rw [← Law.const_mul]
  simp only [squareAt,totalAt,mean_energy,Law.add]
  ring

variable (I) in
theorem squareAt_int (hs : 0 < s) (n r : ℕ) :
    Integrable (squareAt I s n r) (law 3 s) := by
  simp_rw [show squareAt I s n r = _ from funext (squareAt_eq I s n r)]
  exact ((mix_int hs (by intros; norm_num) n r).const_mul _).sub (totalAt_int I hs n r)

theorem markSquare_eq (hs : 0 < s) (n r m : ℕ) :
    markSquare s n r m =
      2 * (∫ ω, mixAt s n r (I := Fin m) (fun _ _ => 1) ω ∂law 3 s) - markTotal s n r m := by
  simp only [markSquare,squareAt_eq,markTotal]
  rw [integral_sub ((mix_int hs (W := fun (_ : Finset (Fin m)) _ => 1)
    (by intros; simp) n r).const_mul _) (totalAt_int _ hs n r),integral_const_mul]

def unseen (s : ℝ) (n r m : ℕ) :=
  (∫ ω, Phi s n ω ∂law 3 s) -
    ∫ ω, snapAt s n r (I := Fin m) (fun _ _ => 1) ω ∂law 3 s

theorem unseen_nn (hs : 0 < s) (n r m : ℕ) : 0 ≤ unseen s n r m :=
  sub_nonneg.mpr (integral_mono (snap_int hs (by intros; simp) _ _) (Phi_integrable hs n)
    fun _ => (le_abs_self _).trans (snap_bound (by intros; simp) _ _ _ _))

end Marks

end PD3
