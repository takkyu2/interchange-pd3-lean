module

public import PD3.InitialCost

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

variable [Nonempty X] {D : Finset X} {a : ℝ}

theorem ray_void (D : Finset X) (r : ℕ)
    (b : (D.card:ℝ) * (((4*r+1)^3:ℕ):ℝ) ≤ vol X/2) :
    1/2 ≤ (uniform X).prob (fun x => Disjoint D (ray Z (Z.root x) r)) := by
  let T := D.biUnion fun y => ball G y (2*r)
  have t : (T.card:ℝ) ≤ vol X / 2 := by
    refine le_trans ?_ b
    exact_mod_cast card_biUnion_le_card_mul D (fun y => ball G y (2*r)) ((4*r+1)^3)
      (fun y _ => by simpa only [show 2*(2*r)+1=4*r+1 by omega] using Z.ball_card y (2*r))
  have c : (uniform X).E (fun x => 1 - ind (x ∈ T)) ≤
      (uniform X).prob (fun x => Disjoint D (ray Z (Z.root x) r)) := by
    apply Law.mono
    intro x
    by_cases h : x ∈ T
    · rw [ind_true h,sub_self]
      exact (ind_mem _).1
    have p : Disjoint D (ray Z (Z.root x) r) := by
      refine disjoint_left.mpr fun y hy e => h (mem_biUnion.mpr ⟨y,hy,?_⟩)
      obtain ⟨i,hi,rfl⟩ := mem_image.mp e
      have v := mem_range.mp hi
      have d : Close (2*r) (axis i + Z.root x) (Z.root x) := by
        intro l
        simp only [axis,Pi.add_apply,abs_le]
        omega
      exact mem_ball.mpr (by simpa only [Z.repr] using Z.project d)
    rw [ind_false h,ind_true p,sub_zero]
  refine le_trans ?_ c
  rw [Law.sub,Law.const,uniform_E,sum_ind]
  have u := (div_le_iff₀ (vol_pos X)).mpr (by linarith only [t] :
    (T.card:ℝ) ≤ 1/2 * vol X)
  linarith

theorem independent_void (D : Finset X) (m : ℝ) (hm : 0 ≤ m) (hv : m ≤ vol X)
    (b : (D.card:ℝ)*m ≤ vol X/2) :
    1/2 ≤ (chooseSet X (m/vol X)).prob (Disjoint D) := by
  have v := div_nonneg hm (vol_pos X).le
  have u := div_le_one_of_le₀ hv (vol_pos X).le
  rw [choose_void v u,sub_eq_add_neg]
  have a : D.card * (m/vol X) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (vol_pos X)]
    linarith
  exact le_trans (by linarith only [a]) (one_add_mul_le_pow (by linarith :
    -2 ≤ -(m/vol X)) D.card)

end Gap

end PD3
