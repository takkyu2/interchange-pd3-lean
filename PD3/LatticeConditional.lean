module

public import PD3.LatticeSymmetry

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

namespace Isotropy

variable {s K : ℝ} {k : ℕ} {d e : Fin 3}

/-- The usual conditional probability on infinite cycles. -/
def onInfinite (s : ℝ) := ProbabilityTheory.cond (law 3 s) (infiniteOrigin s)

theorem event_ne_zero (h : 0 < theta 3 s) : law 3 s (infiniteOrigin s) ≠ 0 := by
  intro he
  rw [← infiniteOrigin_mass,Measure.real_def,he,ENNReal.toReal_zero] at h
  exact h.false

theorem conditional_prob (h : 0 < theta 3 s) : IsProbabilityMeasure (onInfinite s) :=
  cond_isProbabilityMeasure (event_ne_zero h)

theorem conditional_event (s : ℝ) : ∀ᵐ ω ∂onInfinite s, InfiniteAt (lattice s ω) 0 :=
  ae_cond_mem (infiniteOrigin_meas s)

theorem expectation (s : ℝ) (f : Ω → ℝ) :
    (∫ ω, f ω ∂onInfinite s) = (∫ ω in infiniteOrigin s, f ω ∂law 3 s) / theta 3 s := by
  rw [onInfinite,ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    ← infiniteOrigin_mass,Measure.real_def,smul_eq_mul,div_eq_inv_mul]

theorem conditional_moment (hs : 0 < s) (h : 0 < theta 3 s) (k r : ℕ) (d : Fin 3) :
    Integrable (fun ω => latX s k d ω ^ r) (onInfinite s) :=
  (latX_int hs k r d).restrict.smul_measure
    (ENNReal.inv_ne_top.mpr (event_ne_zero h))

theorem centered (hs : 0 < s) (k : ℕ) (d : Fin 3) :
    (∫ ω, latX s k d ω ∂onInfinite s) = 0 := by
  rw [expectation,infinite_centered hs,zero_div]

def cross (s : ℝ) (k : ℕ) (d e : Fin 3) :=
  ∫ ω, latX s k d ω * latX s k e ω ∂onInfinite s

theorem cross_turn (hs : 0 < s) (k : ℕ) (a d e : Fin 3) :
    cross s k d e = cross s k (Axis.swap a d) (Axis.swap a e) := by
  rw [cross, cross, expectation, expectation]
  exact congrArg (fun t => t / theta 3 s)
    ((rotation hs a).test (Axis.rot_twice a) rfl (fun x => (x d : ℝ) * (x e : ℝ)) k)

theorem cross_negative (hs : 0 < s) (k : ℕ) (a : Fin 3) (h : a ≠ 1) :
    cross s k 1 a = 0 := by
  have b := (reflection hs).test (by intro x; ext d; by_cases e : d = 1 <;> simp [Pin.oneNeg,e])
    (by ext; simp [Pin.oneNeg]) (fun x => (x 1 : ℝ) * (x a : ℝ)) k
  simp only [Pin.oneNeg, ite_true, ite_eq_right h, Int.cast_neg, neg_mul, integral_neg] at b
  rw [cross,expectation]
  unfold latX
  exact (congrArg (fun x : ℝ => x / theta 3 s) (eq_zero_of_neg_eq b.symm)).trans
    (zero_div _)

theorem cross_off (hs : 0 < s) (k : ℕ) (a : d ≠ e) : cross s k d e = 0 := by
  rw [cross_turn hs k d, cross_turn hs k 1]
  have f : Axis.swap 1 (Axis.swap d d) = 1 := by
    rw [show Axis.swap d d = 0 from Equiv.swap_apply_right ..,Axis.first]
  rw [f]
  apply cross_negative hs
  exact fun h => a (((Axis.swap d).injective ((Axis.swap 1).injective (h.trans f.symm))).symm)

theorem cross_diag (hs : 0 < s) (k : ℕ) (d : Fin 3) :
    cross s k d d = varInfinite s k := by
  have r := cross_turn hs k d 0 0
  rw [Axis.first] at r
  rw [← r,cross,expectation,var_eq hs,rawSecond]
  simp only [_root_.sq]
  rfl

theorem covariance_eq (hs : 0 < s) (k : ℕ) (d e : Fin 3) :
    covariance (latX s k d) (latX s k e) (onInfinite s) =
      if d = e then varInfinite s k else 0 := by
  simp only [covariance,centered hs, sub_zero]
  split
  · subst e
    exact cross_diag hs k d
  · exact cross_off hs k ‹d ≠ e›

theorem variance_eq (hs : 0 < s) (k : ℕ) (d : Fin 3) :
    variance (latX s k d) (onInfinite s) = varInfinite s k := by
  rw [← covariance_self (latX_meas s k d).aemeasurable, covariance_eq hs, ite_eq_left rfl]

def Rate (s K : ℝ) : Prop :=
  IsProbabilityMeasure (onInfinite s) ∧
  (∀ᵐ ω ∂onInfinite s, InfiniteAt (lattice s ω) 0) ∧
  (∀ k (r : ℕ) d, Integrable (fun ω => latX s k d ω ^ r) (onInfinite s)) ∧
  (∀ k d, (∫ ω, latX s k d ω ∂onInfinite s) = 0) ∧
  ∃ κ : ℝ, 0 < κ ∧ K = theta 3 s * κ ∧
    (∀ d, Tendsto (fun k => variance (latX s k d) (onInfinite s) / k) atTop (𝓝 κ)) ∧
    ∀ d e, Tendsto (fun k =>
      covariance (latX s k d) (latX s k e) (onInfinite s) / k) atTop
        (𝓝 (if d = e then κ else 0))

theorem physical_rate (hs : 0 < s) (a : Physical s K) : Rate s K := by
  obtain ⟨h,_,_,κ,p,e,t⟩ := a
  refine ⟨conditional_prob h,conditional_event s,conditional_moment hs h,centered hs,
    κ,p,e,?_,?_⟩
  · intro d
    simp_rw [variance_eq hs]
    exact t
  · intro d f
    simp_rw [covariance_eq hs]
    by_cases b : d = f
    · simp only [b,ite_true]
      exact t
    · simp only [b,ite_false,zero_div]
      exact tendsto_const_nhds

theorem complete :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, Conclusions s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧
        Ranked s ∧ RankedEnds s K ∧ NoMiddle s ∧ FiniteWindow s ∧
        Together.Simultaneous s K ∧ Together.GivenLaw (theta 3 s) K ∧ Rate s K := by
  obtain ⟨s₀,h,t⟩ := Together.conditional_complete
  refine ⟨s₀,h,fun s hs => ?_⟩
  obtain ⟨K,c,u,y,g⟩ := t s hs
  have p := h.trans_le hs
  have hcon := c
  obtain ⟨_,a,_,j,w,_,_,f⟩ := c
  have r := j.rankedEnds
  exact ⟨K,hcon,u,r.ranked wiener_probability,r,r.no_middle p,
    f.finite w.2.2.2.1,y,g,physical_rate p a⟩

end Isotropy

end PD3
