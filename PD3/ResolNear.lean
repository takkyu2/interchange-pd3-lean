module

public import PD3.ResolSize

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


open Current.Resol

theorem close_product {a b c d ε : ℝ} (i : |a-c| ≤ ε) (j : |b-d| ≤ ε)
    (m : |b| ≤ 1) (n : |c| ≤ 1) (t : ℝ) (k : |t| ≤ 1) :
    |a*(t*b)-c*(t*d)| ≤ 2*ε := by
  rw [show a*(t*b)-c*(t*d) = t*((a-c)*b+c*(b-d)) by ring,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) k).trans
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) m).trans i)
    ((mul_le_of_le_one_left (abs_nonneg _) n).trans j)

namespace Window

variable {D} {D' : Probe I X} {h' : I → Bool} {β ε : ℝ} {x y z : I × X}
  {f : I → ℝ} {T : ℕ}
  (v : D.Window G l h K low) (C : Chart 3 N G) (p : 0 < β)
include v

variable (v' : D'.Window G l h' K low) (d : 0 < T) (b : ∀ i, |f i| ≤ 1)
    (t : tight β ε H) (g : D.test f = D'.test f)
    (loc : D.near G z.2 (2*H+1) h D' h') (q : z ∈ D.events h)
include C p v' d b t g loc q

theorem ray_same (a : X) (u : x ∈ D.events h) (k : G.dist z.2 x.2 ≤ H) :
    |D.ray h β f (Tent.weight G T a) z x - D'.ray h' β f (Tent.weight G T a) z x| ≤
      2 * ε := by
  have q' := (loc z (by rw [G.self]; omega)).2.1.mp q
  obtain ⟨_,w,e⟩ := loc x (by omega)
  have f₁ := v.jump_same C p v' u (w.mp u) z.2 loc t (x := z) (by rw [G.self]; omega)
  unfold ray
  rw [← e,← g]
  simp only [transition,← Law.const_mul,← Law.sub]
  refine (abs_average _ _).trans (((joint D.p).mono_on (g := fun _ => 2*ε)
    fun y l => ?_).trans_eq (Law.const ..))
  have m : G.dist z.2 (D.bare.perm y x).2 ≤ H+1 :=
    C.triangle k (v.gate_step l x (M := 0) (η := fun _ _ => 0) le_rfl (by simp [tame])).1
  have f₂ := v.jump_same C p v' q q' z.2 loc t m
  apply close_product f₁ f₂
  · rw [abs_of_nonneg (v.jump_nn p _ _)]
    exact v.jump_le p q _
  · rw [abs_of_nonneg (v'.jump_nn p _ _)]
    exact v'.jump_le p (w.mp u) _
  rw [D.test_row,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((D.spatial_bound _ _ _).trans (b _))).trans
    (tent_unit G d a _)


theorem flash_same (a : X) :
    |D.flash h β f (Tent.weight G T a) z - D'.flash h' β f (Tent.weight G T a) z| ≤
      4 * ((1+K) * vol X) * ε := by
  let U := D.events h
  let V := D'.events h'
  let F := D.ray h β f (Tent.weight G T a) z
  let F' := D'.ray h' β f (Tent.weight G T a) z
  have q' := (loc z (by rw [G.self]; omega)).2.1.mp q
  let L := fun x => if x ∈ U then F x else 0
  let L' := fun x => if x ∈ V then F' x else 0
  have w (x : I × X) (_ : x ∈ U ∪ V) : |L x - L' x| ≤ 2*ε := by
    unfold L L'
    rcases le_or_gt (G.dist z.2 x.2) H with c|c
    · have e : x ∈ U ↔ x ∈ V := (loc x (by omega)).2.1
      by_cases l₁ : x ∈ U
      · rw [ite_eq_left l₁,ite_eq_left (e.mp l₁)]
        exact v.ray_same C p v' d b t g loc q a l₁ c
      rw [ite_eq_right l₁,ite_eq_right (mt e.mpr l₁),sub_self,abs_zero]
      exact mul_nonneg (by norm_num) t.1
    rw [two_mul]
    apply (abs_sub ..).trans
    apply add_le_add
    · split
      · next m => exact v.ray_far C p d b q a t m c.le
      simpa using t.1
    split
    · next m => exact v'.ray_far C p d b q' a t m c.le
    simpa using t.1
  have y : ((U ∪ V).card:ℝ) ≤ 2*((1+K)*vol X) := by
    rw [two_mul]
    refine le_trans (b := (U.card:ℝ)+V.card) ?_ (add_le_add v.event_volume v'.event_volume)
    exact_mod_cast card_union_le U V
  have k := (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul _ _ _ w)
  rw [sum_sub_distrib,nsmul_eq_mul] at k
  simp only [L,L',← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
    (show U ⊆ U ∪ V from subset_union_left),inter_eq_right.mpr
    (show V ⊆ U ∪ V from subset_union_right)] at k
  exact k.trans ((mul_le_mul_of_nonneg_right y (mul_nonneg (by norm_num) t.1)).trans_eq
    (by ring))


end Window
end Probe
end Gap

end PD3
