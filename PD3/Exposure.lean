module

public import PD3.PublishSum

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)
variable {c p} {P : Finset S}
  {J : Finset S → (G → Bool) → ℝ}
  {g : Finset S → (G → Bool) → S → S → ℝ}

/-- Exposure-conditioned pin-current identity. Both the weights and the test J
may depend on the exposed answers. In the second term J is tested after
leaving out one entire internal cycle. -/
theorem exposure_identity
    (e : ∀ U, within (exposed c U) (J U))
    (b : ∀ U, within (exposed c U) (g U))
    (ok : ∀ U w, Published (c.perm w) P U → J U w ≠ 0 →
      Grounded (freeze c (exposed c U) w) p (P ∪ U) ∧
      Conserved (freeze c (exposed c U) w) (mask U (g U w))) :
    (joint p).E (liveCost c P J g) + 2*(joint p).E (oneCost c P J g) =
      (joint p).E (reference c p P J g) := by
  let f := fun U w => mask U (g U w)
  have a (U) : within (exposed c U) (gateWeight c P J U) :=
    held_weight c P U (J U) (e U)
  have d (U) : within (exposed c U) (f U) :=
    fun w v => congrArg (mask U) (b U w v)
  have r (U) (w) (h : gateWeight c P J U w ≠ 0) :
      Grounded (freeze c (exposed c U) w) p (P ∪ U) ∧
      Conserved (freeze c (exposed c U) w) (f U w) := by
    by_cases z : Published (c.perm w) P U
    · exact ok U w z (by simpa [gateWeight,takeWeight,z] using h)
    exact (h (ite_eq_right z)).elim
  have s := sum_congr (s₁ := univ) rfl (fun U _ => frozen_identity (a U) (d U) (r U))
  rw [sum_add_distrib,← mul_sum] at s
  rw [← Law.sum (joint p) _ (fun U w => gateWeight c P J U w * arcPower c (P ∪ U) (f U w) w),
    ← Law.sum (joint p) _ (fun U w => gateWeight c P J U w * cyclePower c (P ∪ U) (f U w) w),
    ← Law.sum (joint p) _ (fun U w => gateWeight c P J U w * ind (Clear (c.perm w) (P ∪ U)) *
      energy (freeze c (exposed c U) w) p (P ∪ U) (f U w))] at s
  change (joint p).E (fun w => ∑ U, gateWeight c P J U w *
      arcPower c (P ∪ U) (mask U (g U w)) w) +
    2*(joint p).E (fun w => ∑ U, gateWeight c P J U w *
      cyclePower c (P ∪ U) (mask U (g U w)) w) =
    (joint p).E (fun w => ∑ U, gateWeight c P J U w * ind (Clear (c.perm w) (P ∪ U)) *
      remaining c p P g U w) at s
  simp only [live_sum,one_sum,reference_sum] at s
  exact s

def accessible (c : Wiring S G) (p : G → Law Bool) (P U : Finset S) (w : G → Bool) :=
  ind (Grounded (freeze c (exposed c U) w) p (P ∪ U))

theorem accessible_actual {w : G → Bool} (hw : 0 < (joint p).mass w) :
    accessible c p P (dead (c.perm w) P) w = 1 := by
  apply ind_true
  refine Grounded.of_clear hw ?_
  have a : blend (exposed c (dead (c.perm w) P)) w w = w := by
    funext i; simp [blend]
  unfold freeze
  simp only [a]
  exact (all_iff (published_all _ _)).mpr rfl

def refEnergy (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (F : S → S → ℝ)
    (w : G → Bool) := remaining c p P (fun _ _ => F) (dead (c.perm w) P) w

/-- The bound is unconditional on the pin pattern or internal components. -/
theorem complete_identity {F : S → S → ℝ} (p : G → Law Bool) (P : Finset S)
    (h : Conserved c F) :
    (joint p).E (fun w => arcSum (c.perm w) P F) +
      2*(joint p).E (oneCost c P (accessible c p P) (fun _ _ => F)) =
      (joint p).E (refEnergy c p P F) := by
  have a (U) : within (exposed c U) (accessible c p P U) := by
    intro w v
    rw [accessible,accessible,freeze_agree]
  have b := exposure_identity (g := fun _ _ => F) (P := P) (p := p) a
    (fun _ _ _ => rfl) (fun U w _ hJ =>
      ⟨of_not_not (fun n => hJ (ind_false n)),h.masked U w⟩)
  have l : (joint p).E (liveCost c P (accessible c p P) (fun _ _ => F)) =
      (joint p).E (fun w => arcSum (c.perm w) P F) :=
    (joint p).congr_on fun w hw => by simp [liveCost,accessible_actual hw]
  have r : (joint p).E (reference c p P (accessible c p P) (fun _ _ => F)) =
      (joint p).E (refEnergy c p P F) :=
    (joint p).congr_on fun w hw => by simp [reference,refEnergy,accessible_actual hw]
  rwa [l,r] at b

theorem complete_le {F : S → S → ℝ} (p : G → Law Bool) (P : Finset S) (h : Conserved c F) :
    (joint p).E (fun w => arcSum (c.perm w) P F) ≤ (joint p).E (refEnergy c p P F) := by
  rw [← complete_identity p P h]
  apply le_add_of_nonneg_right
  exact mul_nonneg (by norm_num) ((joint p).nonneg_E fun _ =>
    sum_nonneg fun _ _ => mul_nonneg (ind_mem _).1 (sq_nonneg _))

end Current

end PD3
