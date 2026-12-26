module

public import PD3.Freeze
public import PD3.PoissonWire

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)
def within {α : Type*} (A : Finset G) (F : (G → Bool) → α) : Prop :=
  ∀ w v, F (blend A w v) = F w

variable {c p} {P : Finset S} {A : Finset G}
  {J : (G → Bool) → ℝ} {g : (G → Bool) → S → S → ℝ}

omit [DecidableEq S] [Fintype S] in
theorem integrate_cell (φ : Wiring S G → (G → Bool) → ℝ)
    (h : ∀ w v, φ c (blend A w v) = φ (freeze c A w) v) :
    (joint p).E (fun w => (joint p).E (φ (freeze c A w))) = (joint p).E (φ c) := by
  rw [← blend_mean p A (φ c)]
  simp only [h]

/-- Current identity with arbitrary weights based on the published bits.
The event that all arcs hit pins may still constrain the unexposed bits. -/
theorem frozen_identity (e : within A J) (b : within A g)
    (ok : ∀ w, J w ≠ 0 →
      Grounded (freeze c A w) p P ∧ Conserved (freeze c A w) (g w)) :
    (joint p).E (fun w => J w * arcPower c P (g w) w) +
      2 * (joint p).E (fun w => J w * cyclePower c P (g w) w) =
    (joint p).E (fun w => J w * ind (Clear (c.perm w) P) *
      energy (freeze c A w) p P (g w)) := by
  have cell (w) :
      J w * (joint p).E (arcPower (freeze c A w) P (g w)) +
      2 * (J w * (joint p).E (cyclePower (freeze c A w) P (g w))) =
      J w * clearProb (freeze c A w) p P * energy (freeze c A w) p P (g w) := by
    by_cases a : J w = 0
    · simp [a]
    have r := identity (ok w a).1 (ok w a).2
    linarith [congrArg (J w * ·) r]
  have q (w) :
      (joint p).E (fun v => J (blend A w v) * arcPower c P (g (blend A w v)) (blend A w v)) +
      2 * (joint p).E (fun v => J (blend A w v) * cyclePower c P (g (blend A w v)) (blend A w v)) =
      (joint p).E (fun v => J (blend A w v) * ind (Clear (c.perm (blend A w v)) P) *
        energy (freeze c A (blend A w v)) p P (g (blend A w v))) := by
    simp only [e w,b w,freeze_agree,Law.mul_const,Law.const_mul]
    exact cell w
  rw [← blend_mean p A (fun w => J w * arcPower c P (g w) w),
    ← blend_mean p A (fun w => J w * cyclePower c P (g w) w),
    ← blend_mean p A (fun w => J w * ind (Clear (c.perm w) P) *
      energy (freeze c A w) p P (g w)),← Law.const_mul,← Law.add]
  exact (joint p).congr q

def mask (U : Finset S) (g : S → S → ℝ) (z y : S) := if z ∈ U then 0 else g z y

omit [DecidableEq S] [Fintype S] in
theorem exposed_rows (U : Finset S) : ∀ w v z, z ∈ U →
    (freeze c (exposed c U) w).perm v z = c.perm w z :=
  fun w v _ h => fixed_row c h w v

theorem Conserved.masked {f : S → S → ℝ} (h : Conserved c f) (U : Finset S)
    (w : G → Bool) : Conserved (freeze c (exposed c U) w) (mask U f) := by
  let d := freeze c (exposed c U) w
  have a (v : G → Bool) :
      ∑ z, row d (mask U f) v z = (∑ z, row c f (blend (exposed c U) w v) z) -
        ∑ z, if z ∈ U then row c f w z else 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    by_cases p : z ∈ U
    · simp only [row,mask,p,↓reduceIte,fixed_row c p,sub_self]
    simp only [row,mask,p,↓reduceIte,sub_zero]
    rfl
  intro v r
  change (∑ z, row d (mask U f) v z) = ∑ z, row d (mask U f) r z
  rw [a,a,h _ (blend (exposed c U) w r)]

end Current

end PD3
