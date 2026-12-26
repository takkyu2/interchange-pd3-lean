module

public import PD3.PathFlags

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks Marks Stein Equiv
variable {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Perm I} {S : Finset I}
  {D j k : ℕ} {u v : unitInterval} {i : I} {a : Fin k → I}
  {d : Fin 3} {b : I → R3} {ε K : ℝ}

open MaxBlock
variable {w : I → ℝ} {t : unitInterval} {U : ℝ}

open Detect VectorOrder
variable {x : I → ℝ} {g : ℝ}

open Separation Gap Gap.Wind Pulse
variable {s : ℝ} {R : ℕ → ℕ} {m : ℕ}

theorem wobble_avg (p : 6 ≤ (D:ℝ)) (q : (D:ℝ) ≤ g)
    (h : 0 < ε) (l : 1/(D:ℝ) ≤ ε)
    (s : (k:ℝ) * (3*((D+1:ℕ) * (maxCost (K+1) / (D:ℝ)^2 / ε^4))) ≤ ε)
    (z : Eligible g K unitVec S ρ x b) :
    |randomRead (wobble (k := k) D) S ρ x b| ≤ 5*ε := by
  rw [random_eq]
  have r : 0 < (D:ℝ) := by linarith
  have v (d : Fin 3) : |T S (fun i => b i d)| ≤ ε :=
    (eligible_axis z (r.trans_le q) d).2.1.trans
      ((one_div_le_one_div_of_le r q).trans l)
  refine over_abs (by positivity) fun a H => ?_
  rw [abs_of_nonneg (Law.nonneg_E _ (fun _ => wobble_nn ..))]
  refine (Law.mono (shuffle S) (fun σ => flagged (σ := σ) H (Nat.cast_pos.mp r) h v)).trans ?_
  rw [Law.add,Law.const]
  linarith only [(flags_cost H p q h z).trans s]

theorem fine_enough (K : ℝ) (k : ℕ) (h : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, 6 ≤ (D:ℝ) ∧ 1/(D:ℝ) ≤ ε ∧
      (k:ℝ) * (3*((D+1:ℕ) * (maxCost (K+1) / (D:ℝ)^2 / ε^4))) ≤ ε := by
  have t : Tendsto (fun D : ℕ => 1/(D:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)
  have b := (t.add (t.pow 2)).mul_const (k * (3 * maxCost (K+1) / ε^4))
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,zero_mul] at b
  filter_upwards [t.eventually (ge_mem_nhds h),b.eventually (ge_mem_nhds h),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (6:ℝ))]
    with D a l p
  have r : 0 < (D:ℝ) := by linarith
  refine ⟨p,a,?_⟩
  refine le_trans (le_of_eq ?_) l
  push_cast
  field_simp

def Modulus (s : ℝ) :=
  ∀ k (δ : ℝ), 0 < δ → ∀ᶠ D in atTop, ∀ᶠ n in atTop,
    (∫ o, read (wobble D) o ∂observation s n k) < δ

theorem path_modulus (hs : 0 < s) (t₀ : 0 < theta 3 s) (a₀ : Ranked s)
    (p₀ : admissible m R) (bu : BatchSmall (fun q => budgetAvg s R (logRank q)))
    (ex : ExcessLimit s K R) (re : Rearranged s R) :
    Modulus s := by
  intro k δ p
  let ε := δ/7
  have h : 0 < ε := by unfold ε; positivity
  filter_upwards [fine_enough K k h] with D hd
  have z := logSide_top.eventually (eventually_gt_atTop 0)
  have u := transport (ζ := unitVec) (f := fun _ _ => (0:ℝ))
    (F := wobble (k := k) D) (e := fun _ => 5*ε) (A := 0) (B := 0)
    hs t₀ a₀ p₀ bu ex re slow_log z (by norm_num) wobble_light wobble_stable le_rfl le_rfl
    (Eventually.of_forall fun _ => by positivity) (fun _ => integrable_const _)
    (fun _ _ => by simp)
  have v : ∀ᶠ q in atTop, ∀ᶠ n in atTop,
      ∀ (ω : Ω) (y : Fin (logRank q n) → Point 3 n) (η : ℝ),
        resolved s n (R n) k η ω y → qualified (logSide n) K unitVec s n (R n) ω y →
        |view s n (R n) (randomRead (wobble (k := k) D)) ω y - 0| ≤
          0 * samplingError s n (R n) ω y + 5*ε +
            0 * view s n (R n) (gaugeSum K unitVec) ω y := by
    refine Eventually.of_forall fun _ => ?_
    filter_upwards [logSide_top.eventually (eventually_ge_atTop (D:ℝ))] with n b ω y η _ r
    rw [sub_zero,zero_mul,zero_add,zero_mul,add_zero]
    exact wobble_avg hd.1 b h hd.2.1 hd.2.2 r
  obtain ⟨w,c,b⟩ := u v
  filter_upwards [c.eventually (gt_mem_nhds h)] with n e
  rw [observation_eq s n (read_lip wobble_stable (by norm_num)).continuous.measurable
    (read_bound wobble_light)]
  have r := b n
  rw [integral_zero,sub_zero] at r
  refine (le_abs_self _).trans_lt (r.trans_lt ?_)
  unfold ε at *
  linarith

theorem endpoint_modulus : ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, 0 ≤ K →
    RankedEnds s K → Modulus s := by
  obtain ⟨s₀,_,init⟩ := ranked_and_mass
  filter_upwards [rearrangement,excess_limit,eventually_ge_atTop s₀,eventually_gt_atTop 0]
    with s y e j hs
  obtain ⟨R,m,p,_,a,c,g,w⟩ := y
  obtain ⟨_,t,h,_⟩ := init s j
  exact fun K hk z => path_modulus hs t h p c (e m R p a K ((w K hk).mp z)) g

end ArcRoot

end PD3
