module

public import PD3.MassIdentification
public import PD3.InfiniteCondition

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


variable {s : ℝ} {M : ℕ → ℕ}

theorem longFraction_mono (s : ℝ) (n : ℕ) (ω : Ω) {a b : ℕ} (h : a ≤ b) :
    longFraction n (box s n ω) b ≤ longFraction n (box s n ω) a :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,
      fun i hi => (mem_filter.mp e).2 i (hi.trans_le h)⟩))) (by positivity)

theorem long_error (hs : 0 < s) (n M k : ℕ) (h : k ≤ M) :
    (∫ ω : Ω, (longFraction n (box s n ω) M - theta 3 s)^2 ∂law 3 s) ≤
      (torusTail 3 s k n ^ 2 + 12*s*k^2 / V n) -
        2*theta 3 s * torusTail 3 s M n + (theta 3 s)^2 := by
  let F := fun ω : Ω => longFraction n (box s n ω) M
  have i := (mass_expectation (dim := 3) s n M).1
  have v := (long_square s n M).1
  have b := (integral_mono v (long_square s n k).1 fun ω =>
    pow_le_pow_left₀ (by unfold longFraction; positivity) (longFraction_mono s n ω h) 2).trans
      (long_variance hs n k)
  change (∫ ω, (F ω-theta 3 s)^2 ∂law 3 s) ≤ _
  have e : (fun ω => (F ω-theta 3 s)^2) =
      (fun ω => F ω^2 - 2*theta 3 s * F ω + theta 3 s^2) := by ext; ring
  rw [e,integral_add (f := fun ω => F ω^2 - 2*theta 3 s * F ω)
      (v.sub (i.const_mul _)) (integrable_const _),
    integral_sub v (i.const_mul (2*theta 3 s)),integral_const_mul,integral_const,
    probReal_univ,one_smul]
  rw [(mass_expectation (dim := 3) s n M).2]
  exact add_le_add (sub_le_sub b le_rfl) le_rfl

/-- A cutoff with the correct mean automatically concentrates. The
concentration estimate itself is applied only below the side length. -/
theorem sample_mass (hs : 0 < s) (v : Tendsto M atTop atTop)
    (a : Tendsto (fun n => torusTail 3 s (M n) n) atTop (𝓝 (theta 3 s))) :
    Tendsto (fun n => ∫ ω : Ω, (longFraction n (box s n ω) (M n) - theta 3 s)^2 ∂law 3 s)
      atTop (𝓝 0) := by
  obtain ⟨y,z⟩ := Gap.smaller sqrt_cut.smallSide sqrt_diverges v
  have h := ((((growing_tail hs y z).pow 2).add (variance_shrinks s y)).sub
    (a.const_mul (2*theta 3 s))).add_const (theta 3 s ^ 2)
  rw [show theta 3 s^2+0-2*theta 3 s*theta 3 s+theta 3 s^2 = 0 by ring] at h
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => long_error hs n (M n) _ (min_le_right ..)) h

theorem sample_second (hs : 0 < s) (v : Tendsto M atTop atTop)
    (a : Tendsto (fun n => torusTail 3 s (M n) n) atTop (𝓝 (theta 3 s))) :
    Tendsto (fun n => ∫ ω : Ω, longFraction n (box s n ω) (M n) ^ 2 ∂law 3 s)
      atTop (𝓝 (theta 3 s^2)) := by
  have h := ((sample_mass hs v a).add
    (a.const_mul (2*theta 3 s))).sub_const (theta 3 s ^ 2)
  rw [show 0+2*theta 3 s*theta 3 s-theta 3 s^2 = theta 3 s^2 by ring] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  let F := fun ω : Ω => longFraction n (box s n ω) (M n)
  have i := (mass_expectation (dim := 3) s n (M n)).1
  have v' := (long_square s n (M n)).1
  have e : (fun ω => (F ω-theta 3 s)^2) =
      (fun ω => F ω^2 - 2*theta 3 s * F ω + theta 3 s^2) := by ext; ring
  change (∫ ω, (F ω-theta 3 s)^2 ∂law 3 s) + _ - _ = _
  rw [e,integral_add (f := fun ω => F ω^2 - 2*theta 3 s * F ω)
      (v'.sub (i.const_mul _)) (integrable_const _),
    integral_sub v' (i.const_mul (2*theta 3 s)),integral_const_mul,integral_const,
    probReal_univ,one_smul]
  rw [(mass_expectation (dim := 3) s n (M n)).2]
  ring

theorem polynomial_concentration (m : ℕ) (p : 0 < m) :
    ∀ᶠ s : ℝ in atTop, ∀ M : ℕ → ℕ, Tendsto M atTop atTop →
      (∀ᶠ n in atTop, M n^m * side n ≤ (volumeN n)^m) →
      Tendsto (fun n => ∫ ω : Ω, (longFraction n (box s n ω) (M n)-theta 3 s)^2 ∂law 3 s)
        atTop (𝓝 0) := by
  filter_upwards [eventually_gt_atTop 0,polynomial_tail m p] with s hs u
  exact fun M v h => sample_mass hs v (u M v h)

end PD3
