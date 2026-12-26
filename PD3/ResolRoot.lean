module

public import PD3.ResolNear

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

def atSite (h : I → Bool) (a : X) := (D.events h).filter fun z => z.2 = a

def rootSum (h : I → Bool) (F : I × X → ℝ) (a : X) :=
  ∑ z ∈ D.atSite h a, F z

def lamp (h : I → Bool) (β : ℝ) (f : I → ℝ) (φ : X → ℝ) :=
  D.rootSum h (D.flash h β f φ)

theorem rootSum_total (h : I → Bool) (F : I × X → ℝ) :
    ∑ a, D.rootSum h F a = ∑ z ∈ D.events h, F z :=
  sum_fiberwise (D.events h) Prod.snd F

namespace Window

variable {D} {D' : Probe I X} {h' : I → Bool} {β ε : ℝ} {x y z : I × X}
  {f : I → ℝ} {T : ℕ}
  (v : D.Window G l h K low) (C : Chart 3 N G) (p : 0 < β)
include v

theorem site_card (a : X) : ((D.atSite h a).card:ℝ) ≤ 1+K := by
  have e := v.event_sum (fun x => if x = a then 1 else 0)
    (fun _ => by split <;> norm_num)
  rw [← sum_filter] at e
  simpa [atSite] using e

theorem root_bound {F : I × X → ℝ} {M : ℝ} (a : X) (n : 0 ≤ M)
    (e : ∀ z ∈ D.events h, z.2 = a → |F z| ≤ M) :
    |D.rootSum h F a| ≤ (1+K)*M := by
  refine (abs_sum_le_sum_abs ..).trans
    ((sum_le_card_nsmul _ _ _ (fun z j => e z (mem_filter.mp j).1 (mem_filter.mp j).2)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (v.site_card a) n

theorem root_same {F F' : I × X → ℝ} {M : ℝ} (a : X) (n : 0 ≤ M)
    (u : ∀ z : I × X, z.2 = a → (z ∈ D.events h ↔ z ∈ D'.events h'))
    (e : ∀ z ∈ D.events h, z.2 = a → |F z - F' z| ≤ M) :
    |D.rootSum h F a - D'.rootSum h' F' a| ≤ (1+K)*M := by
  have k : D.atSite h a = D'.atSite h' a := by
    ext z
    simp only [atSite,mem_filter]
    exact and_congr_left (u z)
  rw [rootSum,rootSum,← k,← sum_sub_distrib]
  exact v.root_bound a n e

theorem lamp_total (β : ℝ) (f : I → ℝ) (φ : X → ℝ) :
    ∑ a, D.lamp h β f φ a = β * D.slopeField h β f φ := by
  rw [lamp,rootSum_total,v.slope_flash]

include C p
variable (d : 0 < T) (b : ∀ i, |f i| ≤ 1)
include d b

theorem lamp_bound (m : D.Axial G N f) (k : T ≤ N) (x a : X) :
    |D.lamp h β f (Tent.weight G T x) a| ≤ (1+K) * (37/T^3 * (β⁻¹+1)) :=
  v.root_bound a (by positivity) fun _ q _ => v.flash_bound C p m b d k x q

theorem lamp_far (t : tight β ε H) (x a : X) (j : T+H < G.dist x a) :
    |D.lamp h β f (Tent.weight G T x) a| ≤ (1+K) * ((1+K)*vol X * ε) := by
  have := v.bound
  have := t.1
  exact v.root_bound a (by unfold vol; positivity)
    fun _ q w => v.flash_far C p b d x q t (by rwa [w])

theorem lamp_same (v' : D'.Window G l h' K low) (t : tight β ε H)
    (g : D.test f = D'.test f) (x a : X) (loc : D.near G a (2*H+1) h D' h') :
    |D.lamp h β f (Tent.weight G T x) a - D'.lamp h' β f (Tent.weight G T x) a| ≤
      (1+K) * (4*((1+K)*vol X) * ε) := by
  have := v.bound
  have := t.1
  apply v.root_same a (by unfold vol; positivity)
  · exact fun z e => (loc z (by rw [e,G.self]; omega)).2.1
  exact fun z q w => v.flash_same C p v' d b t g (by rwa [w]) q x


omit C in
theorem top_trace (x : X) :
    |traceWith D.bare D.p (D.test f (Tent.weight G T x)) (D.res h β)| ≤
      (1+K)*vol X / β := by
  let φ := Tent.weight G T x
  refine (abs_average _ _).trans (((joint D.p).mono_on
    (g := fun _ => (1+K)*vol X / β) fun w e => ?_).trans_eq (Law.const ..))
  let F := fun y => row D.bare (D.test f φ) w y * D.res h β (D.bare.perm w y) y
  have c : ∑ y ∈ D.events h, F y = ∑ y, F y := by
    refine sum_subset (subset_univ _) fun y _ a => ?_
    unfold F row
    rw [v.inactive_charge e f φ a,zero_mul]
  change |∑ y, F y| ≤ _
  rw [← c]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ β⁻¹ (fun y a => ?_)).trans ?_)
  · unfold F row
    rw [D.test_row,abs_mul,abs_of_nonneg (nonneg (D.bare_grounded v.active) p.le _ _ _)]
    apply (mul_le_of_le_one_left (nonneg (D.bare_grounded v.active) p.le _ _ _) ?_).trans
    · rw [← one_div,le_div_iff₀' p]
      exact v.jump_le p a _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((D.spatial_bound _ _ _).trans (b _))).trans
      (tent_unit G d _ _)
  rw [nsmul_eq_mul,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right v.event_volume (by positivity)


end Window
end Probe
end Gap

end PD3
