module

public import PD3.MatchIncome

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

open Wind CurrentBand
variable {h : ℕ} {β σ δ ε : ℝ} {ok : Both n t s m → Prop}

open Canopy

open Marks
variable {q e : ℕ}

theorem reference_trial (hs : 0 < s) (d : 0 < δ) (n : ℕ) (ρ : ℝ)
    (g : markedFlux s ρ n - Pin.mean s ρ n 0 ≤ δ) :
    ∀ᶠ m : ℕ in atTop, ∀ (A : Setup) (β : ℝ) (l : List (Indices 3 n s m)),
      Funded A β ρ l → |referenceRate A ρ s n m - Pin.mean s ρ n 0| ≤ 5*δ := by
  have a := (study_limit hs ρ n).div_const (V n)
  have b := (sumTrials_limit hs n (ρ*V n)).div_const (V n)
  have v := V_pos n
  rw [mul_div_cancel_right₀ _ v.ne'] at a
  rw [mul_div_cancel_right₀ _ v.ne',mul_div_cancel_right₀ _ v.ne'] at b
  filter_upwards [(tendsto_order.mp a).1 _ (sub_lt_self _ d),
    (tendsto_order.mp b).2 _ (lt_add_of_pos_right _ d)] with m y z A β l f
  obtain ⟨_,_,_,_,_,_,_,_,hp,hf,hq,_⟩ := f.1
  have w := study_bounds hs hq hp f.2.1 (by linarith) n ρ
  have r := div_le_div_of_nonneg_right w.1 v.le
  have j := div_le_div_of_nonneg_right w.2 v.le
  rw [sub_div,mul_div_assoc] at j
  unfold referenceRate
  change Pin.mean s ρ n 0 - δ < arcStudy n s ρ m / V n at y
  change sumTrials n s (ρ*V n) m / V n < markedFlux s ρ n + δ at z
  rw [abs_le]
  constructor <;> linarith

def TrialLimit (s : ℝ) (q : ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ ρ ∈ Set.Ioc (0:ℝ) 1, logSide n^q ≤ ρ * V n →
    ∀ᶠ m : ℕ in atTop, ∀ (A : Setup) (β : ℝ) (l : List (Indices 3 n s m)),
      Funded A β ρ l → |referenceRate A ρ s n m - Pin.mean s ρ n 0| ≤ 5*δ

theorem trial_limit : ∀ᶠ s in atTop, ∃ q : ℕ, TrialLimit s q := by
  filter_upwards [void_payment,eventually_gt_atTop 0] with s v hs
  obtain ⟨q,g⟩ := v logSide slow_log
  refine ⟨q,fun δ d => ?_⟩
  filter_upwards [g,logSide_top.eventually (eventually_ge_atTop (2/δ))] with n j b ρ u r
  have p := j ρ u r
  have e : 0 < logSide n := lt_of_lt_of_le (by positivity) b
  rw [abs_of_pos e] at p
  exact reference_trial hs d n ρ ((mul_le_mul_iff_right₀ e).mp (p.trans ((div_le_iff₀ d).mp b)))

def Represents (A : Setup) (β ρ δ : ℝ) (h : ℕ) (l : List (Indices 3 n s m)) :=
  Accurate A β ρ (δ^2) h l ∧
  ∀ z, |(rooted (lot n s ρ A.p m)).E (smoothed A l 0 h z) - Pin.mean s ρ n 0| ≤
    δ * (tollFactor A s β + 6)

theorem representation {Q : ℕ} (a : Finance s A β q) (v : TrialLimit s Q)
    (d : 0 < δ) :
    ∀ᶠ h in atTop, ∀ e : ℕ, 0 < e → ∀ᶠ n in atTop, ∀ ρ, Region e (max q Q) n ρ →
      ∀ᶠ m : ℕ in atTop, ∀ l : List (Indices 3 n s m), Funded A β ρ l →
        Represents A β ρ δ h l := by
  filter_upwards [a.2.2.2.2.2.2 (δ^2) (by positivity)] with h k
  intro e he
  filter_upwards [k e he,v δ d,last_top.eventually (eventually_ge_atTop h),
    storm_small A.B A.r s A.p,logSide_top.eventually (eventually_ge_atTop 1),
    logSide_top.eventually (eventually_ge_atTop (4/δ^2)),
    V_limit.eventually (eventually_ge_atTop (1/δ))] with n u y g z r j w
  intro ρ f
  filter_upwards [u ρ (weaker f r (le_max_left ..)),y ρ f.1 (weaker f r (le_max_right ..)).2.1]
    with m b c l a
  have i : Accurate A β ρ (δ^2) h l := ⟨a,g,b⟩
  have d₁ : 4/logSide n ≤ δ^2 := by
    rw [div_le_iff₀' (by linarith : 0 < logSide n)]
    exact (div_le_iff₀ (by positivity)).mp j
  have d₂ : 1/V n ≤ δ := by
    rw [div_le_iff₀' (V_pos n)]
    exact (div_le_iff₀ d).mp w
  refine ⟨i,fun x => ?_⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add (i.reference_gap d d₁ z x)
    (c A β l a)).trans (by linarith))

end Panel
end Gap.Sync

end PD3
