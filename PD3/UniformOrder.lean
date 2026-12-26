module

public import PD3.MarkFlip
public import PD3.PowerLaw

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {π τ : Equiv.Perm X} {x : I → X} {σ : Equiv.Perm I} {i j : I} {r k l : ℕ}

variable {s : ℝ} {R : ℕ → ℕ} {ε : ℕ → ℝ}

theorem shortage_zero (I : Type) [Fintype I]
    (v : Tendsto (fun n => (R n:ℝ)/V n) atTop (𝓝 0)) :
    Tendsto (fun n => shortage I (Point 3 n) (R n)) atTop (𝓝 0) := by
  have h := (v.add (V_limit.const_div_atTop 1)).const_mul ((Fintype.card I:ℝ)^2)
  simp only [add_zero,mul_zero,← add_div] at h
  simpa only [shortage,vol_eq] using h

theorem occupied_limit (I : Type) [Fintype I] [DecidableEq I] (hs : 0 < s)
    (l : Tendsto R atTop atTop) (v : Tendsto (fun n => (R n:ℝ)/V n) atTop (𝓝 0))
    (a : Tendsto (fun n => torusTail 3 s (R n) n) atTop (𝓝 (theta 3 s))) :
    Tendsto (fun n => occupied I (spatialLaw s n) (R n))
      atTop (𝓝 (theta 3 s ^ Fintype.card I)) := by
  have p := power_limit hs l a (Fintype.card I)
  have q := p.sub (shortage_zero I v)
  rw [sub_zero] at q
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le q p
    (fun n => (occupied_bounds _ I _).1) (fun n => (occupied_bounds _ I _).2)

theorem score_limit
    (p : Tendsto (fun n => occupied I (spatialLaw s n) (R n))
      atTop (𝓝 (theta 3 s ^ Fintype.card I)))
    (q : Tendsto (fun n => occupied I (spatialLaw s n) (2 * R n))
      atTop (𝓝 (theta 3 s ^ Fintype.card I)))
    (u : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, Pulse.Exchange (spatialLaw s n) (R n) (ε n))
    (σ : Equiv.Perm I) :
    Tendsto (fun n => score (spatialLaw s n) (R n) σ) atTop
      (𝓝 (theta 3 s ^ Fintype.card I / vol (Equiv.Perm I))) := by
  let f (τ : Equiv.Perm I) (n : ℕ) := score (spatialLaw s n) (R n) τ
  have y := (p.sub q).add u
  rw [sub_self,add_zero] at y
  have a (τ : Equiv.Perm I) : Tendsto (fun n => f σ n - f τ n) atTop (𝓝 0) := by
    suffices w : ∀ ρ, Tendsto (fun n => f σ n - f (σ*ρ) n) atTop (𝓝 0) by
      simpa only [mul_inv_cancel_left] using w (σ⁻¹*τ)
    intro ρ
    induction ρ using Equiv.Perm.swap_induction_on' with
    | one => simp only [mul_one,sub_self]; exact tendsto_const_nhds
    | mul_swap ρ i j d ih =>
      have b : Tendsto (fun n => f (σ*ρ) n - f ((σ*ρ)*Equiv.swap i j) n)
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ y
        filter_upwards [h] with n t
        rw [Real.norm_eq_abs]
        exact transpose t _ d
      have w := ih.add b
      simpa only [add_zero,sub_add_sub_cancel,mul_assoc] using w
  have sum := tendsto_finsetSum univ (fun τ _ => a τ)
  simp only [sum_const_zero] at sum
  have y' := (sum.add p).div_const (vol (Equiv.Perm I))
  rw [zero_add] at y'
  refine y'.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [f]
  rw [sum_sub_distrib,total_score,sub_add_cancel,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (vol_pos (Equiv.Perm I)).ne'

theorem order_limit :
    ∀ᶠ s : ℝ in atTop, ∃ R : ℕ → ℕ,
      Tendsto (fun n => (R n:ℝ)/V n) atTop (𝓝 0) ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (σ : Equiv.Perm I),
        Tendsto (fun n => score (spatialLaw s n) (R n) σ) atTop
          (𝓝 (theta 3 s ^ Fintype.card I / vol (Equiv.Perm I))) := by
  filter_upwards [Pulse.scales,eventually_gt_atTop 0] with s t hs
  obtain ⟨R,ε,l,v,u,c,w⟩ := t
  have y := c 1 (by decide)
  simp only [one_mul] at y
  have l' := tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left (R n) (by decide : 0 < 2)) l
  have v' : Tendsto (fun n => ((2*R n:ℕ):ℝ)/V n) atTop (𝓝 0) := by
    simpa only [mul_zero,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using v.const_mul 2
  exact ⟨R,v,fun I _ _ => score_limit (occupied_limit I hs l v y)
    (occupied_limit I hs l' v' (c 2 (by decide))) u w⟩

end Marks

end PD3
