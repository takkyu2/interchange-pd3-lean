module

public import PD3.OmittedZero

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


open Alarm
variable (C : Chart 3 N G) {q : ℝ} {s : X → X}

variable {T : ℕ}

include C in
omit [DecidableEq X] in
theorem weight_distance (p : 0 < T) (x : X) {y z : X} (k : G.dist y z ≤ r) :
    |Tent.weight G T x y - Tent.weight G T x z| ≤ (r:ℝ) / (T:ℝ)^3 := by
  have l := C.triangle (le_refl (G.dist x y)) k
  have w := C.triangle (le_refl (G.dist x z)) (by rwa [C.symm z y] : G.dist z y ≤ r)
  have b : |Tent.peak G T x y - Tent.peak G T x z| ≤ (r:ℝ) := by
    unfold Tent.peak
    rw [abs_sub_le_iff]
    constructor <;> rw [sub_le_iff_le_add] <;> norm_cast <;> omega
  rw [Tent.weight,Tent.weight,← mul_sub,abs_mul,abs_of_nonneg (Tent.coef_le p).1]
  exact (mul_le_mul (Tent.coef_le p).2 b (abs_nonneg _) (by positivity)).trans_eq (by ring)

variable {D C} {f : I → ℝ}

theorem Window.actual_port (v : D.Window G l h K low) (z : I × X)
    (d : row D.C₀.wiring (GateCharge.spatial D.C₀ f) D.w z ≠ 0) :
    (D.C.edge z.1).Touch z.2 ∧ h z.1 = true := by
  apply v.moving_port (f := f) v.active z
  rw [row,D.bare_self]
  exact d

theorem Window.row_oscillation (v : D.Window G l h K low) (C : Chart 3 N G)
    (b : ∀ i, |f i| ≤ 1) (p : 0 < T) (x y : X) {z : I × X} (k : G.dist y z.2 ≤ r) :
    |row D.C₀.wiring (GateCharge.spatial D.C₀ f) D.w z *
      (Tent.weight G T x (D.C.edge z.1).x - Tent.weight G T x y)| ≤
      ind (z ∈ D.slit h (ball G x (T+r+1))) * ((r+1:ℕ):ℝ) / (T:ℝ)^3 := by
  have l := (ind_mem (z ∈ D.slit h (ball G x (T+r+1)))).1
  by_cases d : row D.C₀.wiring (GateCharge.spatial D.C₀ f) D.w z = 0
  · rw [d,zero_mul,abs_zero]
    positivity
  have g := v.actual_port z d
  have e : G.dist y (D.C.edge z.1).x ≤ r+1 := by
    have j := G.step y _ (v.edges z.1)
    rcases g.1 with h|h <;> rw [h] at k <;> omega
  by_cases j : G.dist x z.2 ≤ T+r+1
  · rw [ind_true ((D.in_slit _ _).mpr ⟨mem_ball.mpr j,g⟩),one_mul,abs_mul]
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) ((D.spatial_bound f z _).trans (b _)))
    rw [abs_sub_comm]
    exact weight_distance C p x e
  have u : T ≤ G.dist x y := by
    have := C.triangle (le_refl (G.dist x y)) k
    omega
  have o : T ≤ G.dist x (D.C.edge z.1).x := by
    have := G.step x _ (v.edges z.1)
    rcases g.1 with h|h <;> rw [h] at j <;> omega
  rw [Tent.weight_off o,Tent.weight_off u,sub_zero,mul_zero,abs_zero]
  positivity

end Probe
end Gap

end PD3
