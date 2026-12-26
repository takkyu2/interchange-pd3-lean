module

public import PD3.MatchRoot

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool CurrentBand Wind
variable {q e M U : ℕ} {ε : ℝ}

variable {R B K : ℕ} {u : ℝ}

/-- Distances for the backward search, the cycle cutoff and each forward leg. -/
structure Depth where
  back : ℕ
  cut : ℕ
  step : ℕ

def Depth.span (D : Depth) (R : ℕ) := R + D.back + D.cut * D.step + 2

def Clear (D : Depth) (R : ℕ) (x : Root n s m) :=
  Serial x.1.2.1 ∧
  Neighbors R (Local D.back) x ∧
  Neighbors (R+D.back) (Predict D.cut) x ∧
  Neighbors (R+D.back) (LoopLocal D.cut D.step) x

theorem reach_choice (s A : ℝ) (he : 0 < ε) :
    ∃ (u : ℝ) (K : ℕ), 0 < u ∧ s ≤ u ∧ 512*u ≤ K ∧ A * (2/u) ≤ ε := by
  obtain ⟨u,hg⟩ := exists_gt (max (max 0 s) (A*2/ε))
  rw [max_lt_iff,max_lt_iff] at hg
  obtain ⟨k,hk⟩ := exists_nat_ge (512*u)
  refine ⟨u,k,hg.1.1,hg.1.2.le,hk,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hg.1.1,mul_comm ε]
  exact ((div_lt_iff₀ he).mp hg.2).le

theorem local_box (hs : 0 < s) (hp : 0 < p) (z : p ≤ 1) (he : 0 < ε) (R : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, ∀ ρ : ℝ, ∀ᶠ m in atTop,
      (rooted (lot n s ρ p m)).prob (fun x => ¬Neighbors R (Local B) x) ≤ ε := by
  obtain ⟨u,B,b,v,d,f⟩ := reach_choice s (count R) he
  refine ⟨B,fun n ρ => ?_⟩
  filter_upwards [local_bound n hs b v d hp z ρ] with m j
  exact (neighbors_bound _ R _ j).trans f

theorem loop_box (hs : 0 < s) (hp : 0 < p) (z : p ≤ 1) (he : 0 < ε) (R M : ℕ) :
    ∃ K : ℕ, ∀ n : ℕ, ∀ ρ : ℝ, ∀ᶠ m in atTop,
      (rooted (lot n s ρ p m)).prob (fun x => ¬Neighbors R (LoopLocal M K) x) ≤ ε := by
  obtain ⟨u,K,b,v,d,f⟩ := reach_choice s (count R * M) he
  refine ⟨K,fun n ρ => ?_⟩
  filter_upwards [local_bound n hs b v d hp z ρ] with m j
  rw [mul_assoc] at f
  exact (neighbors_bound _ R _ (loops_bound _ M j)).trans f

theorem serial_box (hs : 0 < s) (hp : 0 < p) (he : 0 < ε) (n : ℕ) (ρ : ℝ) :
    ∀ᶠ m in atTop, (rooted (lot n s ρ p m)).prob (fun x => ¬Serial x.1.2.1) ≤ ε := by
  filter_upwards [(serial_limit n hs hp ρ).eventually (ge_mem_nhds he)] with m y
  exact rooted_mean _ _ fun _ => y

theorem clear_boxes :
    ∀ᶠ s : ℝ in atTop, ∃ Q : ℕ, ∀ q ≥ Q, ∀ p : ℝ, 0 < p → p ≤ 1 →
    ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ D : Depth, ∀ e : ℕ, ∀ᶠ n in atTop,
    ∀ ρ, Region e q n ρ → ∀ᶠ m in atTop,
      (rooted (lot n s ρ p m)).prob (fun x => ¬Clear D R x) ≤ ε := by
  filter_upwards [prediction,eventually_gt_atTop 0] with s y hs
  obtain ⟨Q,u⟩ := y
  refine ⟨Q,?_⟩
  intro q v p hp z ε he R
  have a : 0 < ε/4 := by positivity
  obtain ⟨B,c⟩ := local_box hs hp z a R
  have h := count_pos (R+B)
  obtain ⟨A,g⟩ := (u q v p hp z _ (div_pos a h)).exists
  obtain ⟨K,f⟩ := loop_box hs hp z a (R+B) (markCut A)
  refine ⟨⟨B,markCut A,K⟩,fun e => ?_⟩
  filter_upwards [g e] with n t
  intro ρ r
  filter_upwards [serial_box hs hp a n ρ,c n ρ,t ρ r,f n ρ] with m a₀ a₁ a₂ a₃
  have d := neighbors_bound _ (R+B) _ a₂
  rw [mul_div_cancel₀ _ h.ne'] at d
  exact (and_bound _ a₀ (and_bound _ a₁ (and_bound _ d a₃))).trans_eq (by ring)

end Gap.Sync

end PD3
