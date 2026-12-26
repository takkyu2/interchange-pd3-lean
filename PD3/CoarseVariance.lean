module

public import PD3.CoarseIdentity
public import PD3.MatchPhysical

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

variable {D J : Finset I} {M t z m K θ : ℝ} {f : I → ℝ}

open Gap Gap.Wind Pin Pulse TraceArc MarkedCurrent PD3.Dyadic VectorOrder
variable {s ρ : ℝ} {n r k Q q₀ : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {P : Finset (Point 3 n)} {x : I → Point 3 n} {c : Bool}

open Gap.Conduct MeshLift
variable {L : ℝ}

open Gap.Sync.Price
variable {H Y : Ω → ℝ}

def Limited (s : ℝ) (c : Bool) (K : ℝ) (q : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    let m : ℝ := logRank q n
    momentAt s n c m 1 1 ≤ K*momentAt s n c m 1 0 + ε*(momentAt s n c m 2 0+1)

theorem scaled_upper {x y z : ℝ} (p : 0 < θ) (u : 0 ≤ z)
    (h : x ≤ y + min (t*θ) (t/θ)*(z+1)) :
    θ*(x-y) ≤ t*(θ^2*z+1) := by
  let a := min (t*θ) (t/θ)
  have b : θ*a ≤ t := (le_div_iff₀' p).mp (min_le_right ..)
  have w : θ*a ≤ t*θ^2 := by
    linarith only [mul_le_mul_of_nonneg_left (show a ≤ t*θ from min_le_left ..) p.le]
  change x ≤ y+a*(z+1) at h
  linarith only [mul_le_mul_of_nonneg_left h p.le,b,mul_le_mul_of_nonneg_right w u]

theorem controlled (d : Limited s c K q₀) (h : 0 < theta 3 s) (hs : 0 < s) (p : 0 < t) :
    ∀ᶠ n in atTop,
      let m : ℝ := logRank q₀ n
      bias s n c m (theta 3 s) t K + lossAt s n c m K/8 ≤
        -K*(momentAt s n c m 0 1-K) := by
  filter_upwards [d (min (t*theta 3 s) (t/theta 3 s)) (lt_min (by positivity) (by positivity))]
    with n a
  dsimp only at a ⊢
  rw [bias_eq hs]
  have l : 0 ≤ momentAt s n c (logRank q₀ n) 2 0 := by
    simp only [momentAt,pow_zero,mul_one]
    exact Law.nonneg_E _ fun _ => integral_nonneg fun _ => sq_nonneg _
  linarith only [scaled_upper h l a]

theorem score_concentration :
    ∀ᶠ s in atTop, 0 < theta 3 s → ∀ (c : Bool) (K : ℝ) (q : ℕ), 2 ≤ q →
      Limited s c K q →
      Tendsto (fun n => momentAt s n c (logRank q n) 0 1) atTop (𝓝 K) →
      Tendsto (fun n => lossAt s n c (logRank q n) K) atTop (𝓝 0) := by
  filter_upwards [bias_lower,eventually_gt_atTop 0] with s l hs
  intro h c K q b d e
  have w := (e.sub_const K).const_mul (-K)
  rw [sub_self,mul_zero] at w
  refine Metric.tendsto_nhds.mpr fun ε a => ?_
  let t := min (1/10000000:ℝ) ((ε/32)/(10000000*(1+K^2)))
  have p : 0 < t := lt_min (by norm_num) (by positivity)
  have i : 10000000*t ≤ 1 := (le_div_iff₀' (by norm_num)).mp (min_le_left ..)
  have k : 10000000*t*(1+K^2) ≤ ε/32 := by
    have z : t*(10000000*(1+K^2)) ≤ ε/32 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    linarith only [z]
  have g : 0 < ε/32 := by positivity
  filter_upwards [w.eventually (ge_mem_nhds g),l h q b c K t p i _ g,controlled d h hs p]
    with n r u v
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (lossAt_nn ..)]
  dsimp only at r v
  linarith only [k,r,u,v,a]

theorem first_limited :
    ∀ᶠ s : ℝ in atTop, ∀ K, Physical s K → ∀ᶠ q in atTop, Limited s false K q := by
  filter_upwards [mixed_upper] with s h K p
  filter_upwards [h K p] with q a
  intro ε u
  filter_upwards [a ε u] with n e
  dsimp only
  simp only [momentAt_first]
  exact e

theorem scalar_concentration :
    ∀ᶠ s : ℝ in atTop, ∀ K, Physical s K → BernConcentration s K := by
  filter_upwards [Gap.Sync.Panel.pin_mean_limit,score_concentration,first_limited,
    eventually_gt_atTop 0] with s y c v hs K h
  obtain ⟨K',q,_,_,w,d,_⟩ := y
  obtain rfl := Gap.Sync.Panel.physical_unique d h
  filter_upwards [eventually_ge_atTop 2,w.narrow,v K' d] with i b e a
  have j := c d.1 false K' i b a (by simp only [mean_first hs]; exact e)
  simp only [loss_first] at j
  exact j

theorem scalar_winding :
    ∀ᶠ s : ℝ in atTop, ∀ K, Physical s K →
      WindingLimit s K ∧ (∀ d, Blocks.AxisEnd s K d) ∧ WindowLimit s K := by
  filter_upwards [scalar_concentration,scalar_criterion] with s a b K p
  exact ⟨(b K p.2.1.le).1.mpr (a K p),(b K p.2.1.le).2 (a K p)⟩

theorem skew_only :
    ∀ᶠ s : ℝ in atTop, ∀ K, Physical s K → (Conclusions s K ↔ BernSkew s (2*K)) := by
  filter_upwards [Gap.Sync.Panel.bare_two,scalar_concentration,eventually_gt_atTop 0] with s b g hs K h
  rw [b K,two_iff hs K,and_iff_right (g K h)]

theorem complete_scalar :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      Construction 3 s ∧ Ranked s ∧ PairLimit s ∧ MassLimit s ∧ NoMiddle s ∧
      ∃ K : ℝ, Physical s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧ LimitLaw K ∧
        (∀ d, Blocks.AxisEnd s K d) ∧ WindingLimit s K ∧ WindowLimit s K ∧
        BernConcentration s K ∧ (Conclusions s K ↔ BernSkew s (2*K)) := by
  obtain ⟨s₀,p,v⟩ := Gap.Sync.Panel.physical_limits
  obtain ⟨s₁,u⟩ := eventually_atTop.1
    (scalar_concentration.and (scalar_winding.and skew_only))
  refine ⟨max s₀ s₁,p.trans_le (le_max_left ..),fun s hs => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp hs
  obtain ⟨c,d,e,f,g,K,h,i,j,_⟩ := v s a
  obtain ⟨l,m,z⟩ := u s b
  obtain ⟨q,y,w⟩ := m K h
  exact ⟨c,d,e,f,g,K,h,i,j,y,q,w,l K h,z K h⟩

end Coarse
end Marks

end PD3
