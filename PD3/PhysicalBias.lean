module

public import PD3.Boundary
public import PD3.WorkingScale

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid Toth34.Slots Gap Gap.Canopy Two
namespace Pulse

set_option synthInstance.maxSize 512
variable {B J j j₀ R k g r n : ℕ} {s d t low : ℝ} {P : Profile B}
variable {ε : ℝ}

theorem eq_iter (s : ℝ) (n : ℕ) (ω : Ω) (x y : Point 3 n) (i : ℕ) :
    (physical s n ω)^[i] x = y ↔ (box s n ω)^[i] x.val = y.val := by
  rw [← iterate_physical,Subtype.val_inj]

theorem long_physical (s : ℝ) (n : ℕ) (ω : Ω) (x : Point 3 n) (r : ℕ) :
    Long (physical s n ω) x r ↔ Long (box s n ω) x.val r := by
  simp only [Long,ne_eq,eq_iter]

theorem charge_physical (s : ℝ) (n : ℕ) (ω : Ω) (x y : Point 3 n) (r : ℕ) :
    Two.charge (physical s n ω) r x y = Two.charge (box s n ω) r x.val y.val := by
  simp only [Two.charge,Ready,Same,Near,long_physical,eq_iter]

theorem population_eq (s : ℝ) (n : ℕ) (ω : Ω) (r : ℕ) :
    population (physical s n ω) r = longFraction n (box s n ω) r := by
  simp only [population,long_physical,mean_long]

theorem Exchange.bias_bound (h : Exchange (spatialLaw s n) r ε) :
    |bias s n r| ≤ (∫ ω : Ω, longFraction n (box s n ω) r ^ 2 ∂law 3 s) -
      (∫ ω : Ω, longFraction n (box s n ω) (2*r) ^ 2 ∂law 3 s) +
      2*((↑(2*r:ℕ):ℝ)+1) / V n + ε := by
  have a := h.averaged
  have b (ω : Ω) : Two.avg (Two.charge (physical s n ω) r) =
      imbalance n r (box s n ω) := by
    exact congrArg Two.avg (funext fun x => funext fun y => charge_physical s n ω x y r)
  simp only [spatial_E,b,population_eq,vol_eq] at a
  exact a

theorem identity (hs : 0 < s) :
    ∀ (R : ℕ → ℕ) (ε : ℕ → ℝ), Tendsto R atTop atTop →
      Tendsto (fun n => (R n:ℝ)/V n) atTop (𝓝 0) → Tendsto ε atTop (𝓝 0) →
      (∀ c : ℕ, 0 < c → Tendsto (fun n => torusTail 3 s (c * R n) n)
        atTop (𝓝 (theta 3 s))) →
      (∀ᶠ n in atTop, Exchange (spatialLaw s n) (R n) (ε n)) →
      PairLimit s := by
  intro R ε l v u tails swap
  have a := tails 1 (by decide)
  simp only [one_mul] at a
  have b := tails 2 (by decide)
  have k : Tendsto (fun n => 2*R n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) l
  have z := (sample_second hs l a).sub (sample_second hs k b)
  have e := (((v.const_mul 2).add (V_limit.const_div_atTop 1)).const_mul 2)
  have q := (z.add e).add u
  simp only [sub_self,mul_zero,add_zero] at q
  rw [pair_bias_iff hs l v a,tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ q
  filter_upwards [swap] with n h
  rw [Real.norm_eq_abs]
  refine h.bias_bound.trans_eq ?_
  push_cast
  ring

end Pulse

end PD3
