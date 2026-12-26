module

public import PD3.RayVoid

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap

open Canopy Alarm
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  {G : Ground X} {N B J k n j R : ℕ} (Z : Chart 3 N G) {q d s t : ℝ}
  (C : Schedule I X) (p : I → Law Bool)

variable [Nonempty X] {m : ℝ} {r M : ℕ}

def lineAt (r : ℕ) (y : X) := ray Z (Z.root y) r

theorem mixed_void (hm : 0 ≤ m) (hv : m ≤ vol X)
    (b : (M:ℝ) * (((4*r+1)^3:ℕ):ℝ) ≤ vol X/2) (u : (M:ℝ)*m ≤ vol X/2)
    (D : Finset X) (a : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    1/4 * (z * ind (a < D.card ∧ D.card ≤ M)) ≤
      (uniform X).E (fun y => (chooseSet X (m/vol X)).E (fun A =>
        z * ind (a < D.card ∧ Disjoint D (lineAt Z r y ∪ A)))) := by
  by_cases e : a < D.card ∧ D.card ≤ M
  · have l : (D.card:ℝ) ≤ M := Nat.cast_le.mpr e.2
    have i := ray_void Z D r ((mul_le_mul_of_nonneg_right l (by positivity)).trans b)
    have j := independent_void D m hm hv ((mul_le_mul_of_nonneg_right l hm).trans u)
    have c := mul_le_mul i j (by norm_num) ((show (0:ℝ) ≤ 1/2 by norm_num).trans i)
    simp only [Law.prob] at c
    simp only [disjoint_union_right,e.1,true_and,ind_and,lineAt,← mul_assoc,Law.const_mul,
      Law.mul_const,ind_true e.2]
    linarith only [mul_le_mul_of_nonneg_left c hz]
  rw [ind_false e,mul_zero,mul_zero]
  exact Law.nonneg_E _ fun y => Law.nonneg_E _ fun _ => mul_nonneg hz (ind_mem _).1

theorem weighted_avoid (hm : 0 ≤ m) (hv : m ≤ vol X)
    (b : (M:ℝ) * (((4*r+1)^3:ℕ):ℝ) ≤ vol X/2) (u : (M:ℝ)*m ≤ vol X/2)
    {H : (I → Bool) → ℝ} (hz : ∀ w, 0 ≤ H w)
    (D : (I → Bool) → Finset X) (a : ℕ) {Q : ℝ}
    (bound : ∀ y : X, (chooseSet X (m/vol X)).E (fun A =>
      (joint p).E (fun w => H w * ind (a < (D w).card ∧ Disjoint (D w) (lineAt Z r y ∪ A))))
        ≤ Q) :
    (joint p).E (fun w => H w * ind (a < (D w).card ∧ (D w).card ≤ M)) ≤ 4 * Q := by
  have h := (joint p).mono (fun w => mixed_void Z hm hv b u (D w) a (H w) (hz w))
  rw [Law.const_mul,Law.swap (joint p) (uniform X)] at h
  have k := (uniform X).mono bound
  rw [Law.const] at k
  have y := h.trans (le_trans (le_of_eq (Law.congr _ fun x => Law.swap _ _ _)) k)
  linarith only [y]

end Gap

end PD3
