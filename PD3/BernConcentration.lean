module

public import PD3.BernCompare

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current MeshLift
namespace Marks
open Gap Gap.Wind Pin
set_option synthInstance.maxSize 512
variable {s K p : ℝ} {n d m : ℕ}

def bernLoss (s p : ℝ) (n : ℕ) (K : ℝ) :=
  (chooseSet (Point 3 n) p).E fun P => ∫ ω, (costAt s n P ω - K)^2 ∂law 3 s

theorem costLoss_int (hs : 0 < s) (n : ℕ) (P : Finset (Point 3 n)) (K : ℝ) :
    Integrable (fun ω => (costAt s n P ω - K)^2) (law 3 s) ∧
    (∫ ω, (costAt s n P ω - K)^2 ∂law 3 s) =
      costPower s n 2 P - 2*K*costPower s n 1 P + K^2 := by
  have a := costAt_int hs n 2 P
  have b := (costAt_int hs n 1 P).const_mul (2*K)
  have e (u : ℝ) : (u - K)^2 = u^2 - 2*K*u^1 + K^2 := by ring
  simp_rw [e]
  refine ⟨(a.sub b).add (integrable_const _),?_⟩
  have i : Integrable (fun ω => costAt s n P ω ^ 2 - 2*K*costAt s n P ω ^ 1)
      (law 3 s) := a.sub b
  rw [integral_add i (integrable_const _),integral_sub a b,integral_const_mul]
  simp [costPower]

theorem bernLoss_eq (hs : 0 < s) (p : ℝ) (n : ℕ) (K : ℝ) :
    bernLoss s p n K = bernMoment s p n 2 - 2*K*bernMoment s p n 1 + K^2 := by
  unfold bernLoss
  simp_rw [fun P => (costLoss_int hs n P K).2]
  rw [Law.add,Law.sub,Law.const_mul,Law.const]
  rfl

theorem bern_loss_transfer :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, BatchSmall (fun q n =>
      bernLoss s (pinRate q n) n K - pinLoss s n (logRank q n) K) := by
  filter_upwards [bern_batch,eventually_gt_atTop 0] with s a hs
  intro K
  refine ((a 1).sub ((a 0).mul (slow_const (2*K)))).congr fun q n => ?_
  rw [bernLoss_eq hs,(pinLoss_identity hs ..).2]
  norm_num
  ring

def BernConcentration (s K : ℝ) :=
  ∀ᶠ q : ℕ in atTop, Tendsto (fun n => bernLoss s (pinRate q n) n K) atTop (𝓝 0)

theorem bern_iff :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, BernConcentration s K ↔ Concentrates s K := by
  filter_upwards [bern_loss_transfer] with s a
  intro K
  constructor
  · intro h
    filter_upwards [h,(a K).limit] with q y z
    simpa only [sub_sub_cancel,sub_zero] using y.sub z
  intro h
  filter_upwards [h,(a K).limit] with q y z
  simpa only [sub_add_cancel,zero_add] using z.add y

theorem bern_iff_moments :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, BernConcentration s K ↔
      Tendsto (coeff s) atTop (𝓝 K) ∧ MomentUpper s (13*K^2/24) 2 := by
  filter_upwards [bern_iff,concentration_iff] with s a b
  exact fun K => (a K).trans (b K)

theorem strong_iff_bern :
    StrongTheorem ↔ ∀ᶠ s : ℝ in atTop, ∃ K : ℝ,
      Physical s K ∧ Joint s K ∧ BernConcentration s K := by
  rw [strong_iff_sampled]
  constructor
  · intro h
    filter_upwards [h,bern_iff] with s t b
    obtain ⟨K,p,j,c⟩ := t
    exact ⟨K,p,j,(b K).mpr c⟩
  intro h
  filter_upwards [h,bern_iff] with s t b
  obtain ⟨K,p,j,c⟩ := t
  exact ⟨K,p,j,(b K).mp c⟩

theorem mean_coeff_iff :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, Tendsto (coeff s) atTop (𝓝 K) ↔
      ∀ᶠ q in atTop, Tendsto (fun n => Pin.mean s (pinRate q n) n 0) atTop (𝓝 K) := by
  filter_upwards [bern_sampled] with s a
  intro K
  constructor
  · intro t
    filter_upwards [a.1.limit] with q h
    simpa only [sub_add_cancel,zero_add] using h.add t
  intro t
  obtain ⟨q,h,u⟩ := (t.and a.1.limit).exists
  simpa only [sub_sub_cancel,sub_zero] using h.sub u



end Marks

end PD3
