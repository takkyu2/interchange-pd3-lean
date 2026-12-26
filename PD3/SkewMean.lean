module

public import PD3.SkewMesh
public import PD3.SkewWord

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

open CurrentBand Canopy Wind Marks
namespace Price
variable {q e h i : ℕ} {β ε δ : ℝ} {w : ℕ → ℝ}
set_option synthInstance.maxSize 1024

open Panel ProbabilityTheory
variable {P : Finset (Point 3 n)} {K : ℝ} {Q : ℕ}

theorem slant_mesh_close (hs : 0 < s) (hp : 0 < A.p) (b : A.p ≤ 1)
    (d : 0 < δ) (h : |Pin.mean s ρ n 0 - K| ≤ δ)
    (v : markedFlux s ρ n - Pin.mean s ρ n 0 ≤ δ) :
    ∀ᶠ m : ℕ in atTop, |(lot n s ρ A.p m).E (slantDensity A) - 2*K| ≤ 19*δ := by
  filter_upwards [(limit_size s).eventually (ge_mem_nhds hp),
    Metric.tendsto_nhds.mp (tilted_mean hs hp b n ρ) δ d,
    Metric.tendsto_nhds.mp (lost_limit hs ρ n 0) δ d,
    Metric.tendsto_nhds.mp (lost_limit hs ρ n 1) δ d] with m y e f g
  obtain ⟨u,r,_⟩ := mesh_bounds (tor n) hs m (le_trans y b)
  obtain ⟨p,q⟩ := slant_lot hs u.le hp (r.trans y) b n ρ
  rw [Real.dist_eq] at e f g
  have z : (lot n s ρ A.p m).E (slantDensity A) =
      (lot n s ρ A.p m).E (referenceMean (table n s m) slant A.p) / V n := by
    unfold slantDensity
    simp only [div_eq_mul_inv,Law.mul_const]
  rw [z,abs_le]
  constructor <;> linarith only [abs_lt.mp e,abs_lt.mp f,abs_lt.mp g,p,q,abs_le.mp h,v]

theorem slant_mean :
    ∀ᶠ s in atTop, ∀ K, Physical s K → ∃ Q, ∀ A : Setup, 0 < A.p → A.p ≤ 1 →
      SlantMean s K A Q := by
  filter_upwards [void_payment,pin_mean_limit,eventually_gt_atTop 0] with s v k hs K y
  obtain ⟨K',q,_,_,u,p,_⟩ := k
  obtain rfl := physical_unique p y
  obtain ⟨Q,g⟩ := v logSide slow_log
  refine ⟨max q Q,fun A j b ε d => ?_⟩
  let δ := ε/19
  have h : 0 < δ := by unfold δ; positivity
  filter_upwards [u δ h 1 zero_lt_one,g,logSide_top.eventually (eventually_ge_atTop (2/δ)),
    logSide_top.eventually (eventually_ge_atTop 1)] with n z w a t ρ i
  have r := w ρ i.1 (weaker i t (le_max_right ..)).2.1
  have l : 0 < logSide n := by linarith
  rw [abs_of_pos l] at r
  have q₀ := (mul_le_mul_iff_right₀ l).mp (r.trans ((div_le_iff₀ h).mp a))
  have c := slant_mesh_close hs j b h (z ρ (weaker i t (le_max_left ..))) q₀
  rwa [show 19*δ = ε by unfold δ; ring] at c

def SlantSharp (s K : ℝ) (A : Setup) :=
  ∀ w : ℕ → ℝ, Polylog w → ∃ Q, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ρ, Region 1 Q n ρ →
    ∀ᶠ m in atTop, ∀ H Z : draw n s m → ℝ,
    let μ := lot n s ρ A.p m
    (∀ o, 0 ≤ H o) → μ.E (fun o => Z o^4) ≤ w n →
    μ.E (fun o => min (H o) (cap w n) * Z o) ≤
      μ.E (fun o => min (H o) (cap w n) * slantDensity A o) →
    WeakTest μ (2*K) ε H Z

theorem SlantApprox.sharp (u : SlantApprox s A) (k : 0 ≤ K)
    (g : SlantConc s K A Q) : SlantSharp s K A := by
  obtain ⟨a,b⟩ := u
  intro w v
  have t : Scale (cap w) := (scale_abs v).mul Scale.log
  obtain ⟨P,y⟩ := b _ (t.mul Scale.log)
  refine ⟨max P Q,fun ε p => ?_⟩
  obtain ⟨c,δ,h,d,r⟩ := choose_test p a
  filter_upwards [y,g δ d,cap_big w p d,
    logSide_top.eventually (eventually_ge_atTop 1)] with n i l j e
  intro ρ z
  filter_upwards [i ρ (weaker z e (le_max_left ..)),l ρ (weaker z e (le_max_right ..))]
    with m v₀ t₀ H Z
  intro μ h₀ f g₀
  have x := j.1
  exact weighted v₀ p h (mul_nonneg zero_le_two k) x h₀ g₀
    ((div_le_div_of_nonneg_right f (by positivity)).trans j.2.2) t₀ j.2.1 r

theorem slant_sharp :
    ∀ᶠ s in atTop, ∃ (A : Setup) (β K : ℝ) (q : ℕ),
      Suitable s A β q ∧ Physical s K ∧ SlantSharp s K A := by
  filter_upwards [suitable,trial_limit,pin_mean_limit,slant_mean] with s z y x h
  obtain ⟨A,β,q,u⟩ := z
  obtain ⟨Q,v⟩ := y
  obtain ⟨K,_,_,_,_,p,_⟩ := x
  obtain ⟨_,_,hp,hf,_⟩ := u.1.1
  obtain ⟨_,j⟩ := h K p
  have r := slant_concentrates (dual_control u.1 v) (j A hp (by linarith))
  exact ⟨A,β,K,q,u,p,u.slant_bound.sharp p.2.1.le r⟩
end Price
end Gap.Sync

end PD3
