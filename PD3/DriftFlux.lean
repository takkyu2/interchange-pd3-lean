module

public import PD3.DriftBase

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


structure Window (G : Ground X) (l : List I) (h : I → Bool) (K low : ℝ) : Prop where
  active : D.Active
  rates : D.p = Flags.rates low h
  positive : 0 < low
  half : low ≤ 1/2
  bound : 0 ≤ K
  complete : Flags.Complete D.C G l K h
  order : ∃ m, D.C.order = l ++ m
  edges : ∀ i, D.C.edge i ∈ G.edges

namespace Window
variable {D} (v : D.Window G l h K low) (u : I × X → ℝ)
include v

theorem actual_cost (z : I × X) :
    low * (D.stepDiff u z)^2 ≤ D.heatAt u z := by
  obtain ⟨i,x⟩ := z
  have t := D.heat_lower u i x D.w
  rw [D.bare_self] at t
  have a : low ≤ (D.p i).mass (D.w i) := by
    rw [v.rates]
    exact Flags.actual v.positive v.half (by rw [← v.rates]; exact v.active) i
  exact (mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans t

theorem idle_step (i : I) (x : X) (k : u (i,x) = transition D.bare D.p u (i,x))
    (d : ¬((D.C.edge i).Touch x ∧ h i = true)) : D.stepDiff u (i,x) = 0 := by
  have e := v.rates
  have a := v.active
  have t (v : I → Bool) (p : 0 < (joint D.p).mass v) :
      (D.bare).perm v (i,x) = D.truePerm (i,x) := by
    change D.C₀.perm (blend (D.locked) D.w v) (i,x) = D.C₀.perm D.w (i,x)
    by_cases z : (D.C.edge i).Touch x
    · have j : h i ≠ true := fun r => d ⟨z,r⟩
      have l : v i ≠ true := fun r => j (Flags.status (p := low) (by rwa [← e] : 0 <
        (joint (Flags.rates low h)).mass v) r)
      have m : D.w i ≠ true := fun r => j (Flags.status (p := low) (by rw [← e]; exact a : 0 <
        (joint (Flags.rates low h)).mass D.w) r)
      simp [Circuit.action,blend,Bool.eq_false_iff.mpr l,Bool.eq_false_iff.mpr m]
    rw [D.C₀.fixed _ _ _ z,D.C₀.fixed _ _ _ z]
  apply sub_eq_zero.mpr
  exact ((k).trans (((joint D.p).congr_on fun v p => congrArg u (t v p)).trans
    (Law.const ..))).symm


theorem flux_bound (k : D.Idle h u) (x : X) :
    D.flux u x ^ 2 ≤ ((2+K)/low) * D.bill u x := by
  obtain ⟨i₁,stop⟩ := k
  have z := v.positive
  let T := (Flags.incident D.C x).filter (fun i => h i = true)
  let U := insert D.i₀ (insert i₁ T)
  have t : (U.card:ℝ) ≤ 2+K := by
    have g : (U.card:ℝ) ≤ T.card+1+1 := by
      exact_mod_cast (card_insert_le D.i₀ (insert i₁ T)).trans
        (Nat.add_le_add_right (card_insert_le i₁ T) 1)
    have p : (T.card:ℝ) ≤ K := v.complete.2 x
    linarith
  have m : D.flux u x = ∑ i ∈ U, |D.stepDiff u (i,x)| := by
    apply (sum_subset (subset_univ U) ?_).symm
    intro i _ hi
    have d : i ≠ D.i₀ := fun r => hi (mem_insert.mpr (.inl r))
    have d₁ : i ≠ i₁ := fun b => hi (mem_insert.mpr (.inr (mem_insert.mpr (.inl b))))
    have f : ¬((D.C.edge i).Touch x ∧ h i = true) := fun r =>
      hi (mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,r.1⟩,r.2⟩)))))
    rw [stop i x d d₁ f,abs_zero]
  rw [m]
  have g := weighted_cauchy U (fun _ => 1/low) (fun i => D.heatAt u (i,x))
    (fun i => |D.stepDiff u (i,x)|) (fun _ => by positivity)
    (fun i => D.heat_nonneg u (i,x)) (by
      intro i _
      rw [sq_abs,one_div,inv_mul_eq_div]
      apply (le_div_iff₀' z).mpr
      exact v.actual_cost u (i,x))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at g
  exact g.trans (mul_le_mul (div_le_div_of_nonneg_right t z.le)
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => D.heat_nonneg u _))
    (sum_nonneg fun _ _ => D.heat_nonneg u _)
    (div_nonneg ((Nat.cast_nonneg _).trans t) z.le))


theorem harmonic_idle (i₁ : I)
    (b : ∀ z, z.1 ≠ D.i₀ → z.1 ≠ i₁ → u z = transition D.bare D.p u z) :
    D.Idle h u :=
  ⟨i₁,fun i x k g => v.idle_step u i x (b (i,x) k g)⟩

end Window
end Probe
end Gap

end PD3
