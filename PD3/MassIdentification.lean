module

public import PD3.GapRisk
public import PD3.Tune
public import Specification

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)


variable {B W m : ℕ} {t s d : ℝ}

/-- One limit in the side length. The upper length can be chosen after the
volume and all numerical constants, uniformly in the specified range. -/
theorem moving_bound (b : 100000 ≤ B) (w : 10 ≤ W) (b' : 2^W ≤ B)
    (p : 0 < m) (h : 5*m ≤ W)
    (P : Profile B) (dt : P.a.δ = 1/t^104) (cost : Costs B P.n t s d) (hs : 8*P.s.u ≤ s) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, M^m * side n ≤ (volumeN n)^m →
      torusTail 3 s (localCut B W n) n - torusTail 3 s M n ≤ residue B W P.n s d t n := by
  have tp : 0 < t := by linarith [cost.1]
  filter_upwards [level_ok b P.a, fit_reach b w P.a P.n,
    pin_bound b w b' P.a P.n, cover_small (B := B) b (W := W) (by omega) P.a
      (by positivity : 0 ≤ t^103),eventually_ge_atTop (B^P.n)] with n g e z a y
  intro M hm
  have l : B^P.n ≤ side n := y.trans (Nat.le_add_right ..)
  have u := physical_gap g.1 P g.2 dt cost hs l (Nat.div_le_self _ _) e.1 e.2.1 M
  refine u.trans (add_le_add (add_le_add le_rfl a) ?_)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right z
    (Nat.cast_nonneg _)) (V_pos n).le).trans (constrained g.1 p hm h)

theorem smaller {f u : ℕ → ℕ} (a : smallSide f) (b : Tendsto f atTop atTop)
    (c : Tendsto u atTop atTop) :
    smallSide (fun n => min (f n) (u n)) ∧
    Tendsto (fun n => min (f n) (u n)) atTop atTop := by
  constructor
  · exact squeeze_zero (fun _ => by positivity) (fun _ =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left ..)) (Nat.cast_nonneg _)) a
  exact tendsto_atTop.mpr fun k =>
    (b.eventually (eventually_ge_atTop k)).and (c.eventually (eventually_ge_atTop k)) |>.mono
      (fun n h => le_min h.1 h.2)

/-- Mass beyond a moving polynomial cutoff. No distributional assumption
on the largest cycles goes into this result. -/
theorem fixed_base (b : 100000 ≤ B) (w : 10 ≤ W) (b' : 2^W ≤ B)
    (p : 0 < m) (h : 5*m ≤ W)
    (P : Profile B) (dt : P.a.δ = 1/t^104) (cost : Costs B P.n t s d) (hs : 8*P.s.u ≤ s)
    {M : ℕ → ℕ} (v : Tendsto M atTop atTop)
    (size : ∀ᶠ n in atTop, M n^m * side n ≤ (volumeN n)^m) :
    Tendsto (fun n => torusTail 3 s (M n) n) atTop (𝓝 (theta 3 s)) := by
  have sp : 0 < s := by linarith [P.s.up]
  have a := cut_small b w P.a
  have c := cut_top (B := B) (by omega) (W := W) (by omega)
  obtain ⟨y,z⟩ := smaller a c v
  have l := (growing_tail sp a c).sub (residue_zero b (W := W) (by omega) P.n s d t)
  rw [sub_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l (growing_tail sp y z) ?_
    (Eventually.of_forall fun n => tail_anti s n (min_le_right ..))
  filter_upwards [moving_bound b w b' p h P dt cost hs,size] with n u e
  exact sub_le_comm.mp (u _ e)

end Gap

theorem polynomial_tail (m : ℕ) (p : 0 < m) :
    ∀ᶠ s : ℝ in atTop, ∀ M : ℕ → ℕ, Tendsto M atTop atTop →
      (∀ᶠ n in atTop, M n^m * side n ≤ (volumeN n)^m) →
      Tendsto (fun n => torusTail 3 s (M n) n) atTop (𝓝 (theta 3 s)) := by
  let W := 10+5*m
  let B := max (max 100000 (81^4*320^2)) (max (8^111) (2^W))
  have b : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have c : Ample B := (le_max_right ..).trans (le_max_left ..)
  have d : 8^111 ≤ B := (le_max_left ..).trans (le_max_right ..)
  have b' : 2^W ≤ B := (le_max_right ..).trans (le_max_right ..)
  filter_upwards [Gap.adapt b c d] with s hs
  obtain ⟨P,t,r,h,dt,cost⟩ := hs
  exact fun _ e f => Gap.fixed_base b (Nat.le_add_right ..) b' p
    (Nat.le_add_left ..) P dt cost h e f

theorem square_tail :
    ∀ᶠ s : ℝ in atTop, Tendsto (fun n => torusTail 3 s (square n) n)
      atTop (𝓝 (theta 3 s)) := by
  filter_upwards [polynomial_tail 1 (by decide)] with s hs
  exact hs square square_limit (Eventually.of_forall fun n => by
    rw [pow_one,pow_one,square,volumeN,pow_succ _ 2])

/-- The additive L² offset is kept and the denominator is not rounded. -/
theorem mass_limit : ∀ᶠ s : ℝ in atTop, MassLimit s := by
  filter_upwards [square_tail] with s hs
  have l := inv_side_limit.add hs
  rw [zero_add] at l
  exact l.congr' (Eventually.of_forall fun n => (Nm_eq s n).symm)

theorem mass_identification :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → MassLimit s ∧ NoMiddle s := by
  obtain ⟨u,h⟩ := eventually_atTop.mp mass_limit
  exact ⟨max u 1,by positivity,fun s hs =>
    ⟨h s ((le_max_left ..).trans hs),(Nm_limit_iff (by linarith [le_max_right u (1:ℝ)])).mp
      (h s ((le_max_left ..).trans hs))⟩⟩

end PD3
