module

public import PD3.MatchRates
public import PD3.ConductResults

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

open Marks
theorem wide_region (q : ℕ) : ∀ᶠ m : ℕ in atTop, Region 9 q (m^8) (1/m) := by
  have o : ∀ᶠ m : ℕ in atTop, m^8 ≤ m^8 := Eventually.of_forall fun _ => le_rfl
  obtain ⟨c,z⟩ := Pin.diagonal_window o
  filter_upwards [z,wide_density,c.eventually (slow_log.pow q).lt_side] with m r h a
  exact ⟨r.1,(le_abs_self _).trans (a.le.trans r.2),h⟩

theorem narrow_region (q : ℕ) : ∀ᶠ i in atTop, ∀ᶠ n in atTop, Region 1 q n (pinRate i n) := by
  filter_upwards [logRank_large (slow_log.pow q)] with i v
  filter_upwards [v,rate_mem i,low_density i] with n g t r
  exact ⟨t,by rw [pinRate,div_mul_cancel₀ _ (V_pos n).ne']; exact g,r⟩

theorem region_raise {e q E : ℕ} (v : Region e q n ρ) (w : e ≤ E) : Region E q n ρ :=
  ⟨v.1,v.2.1,(mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v.1.1.le v.1.2 w)
    (sideR_pos n).le).trans v.2.2⟩

theorem RateCauchy.wide {q : ℕ} (v : RateCauchy s q) : ∃ K : ℝ, WidePin s K := by
  refine cauchySeq_tendsto_of_complete ?_
  refine Metric.cauchySeq_iff.mpr fun ε d => ?_
  obtain ⟨N,g⟩ := v (ε/2) (by positivity) 9 (by decide)
  obtain ⟨k,f⟩ := eventually_atTop.1 ((wide_region q).and
    (Pin.grow_eight.eventually (eventually_ge_atTop N)))
  refine ⟨k,fun i p j r => ?_⟩
  rw [Real.dist_eq]
  exact (g _ (f i p).2 _ (f j r).2 _ _ (f i p).1 (f j r).1).trans_lt (by linarith)

def UniformMean (s K : ℝ) (q : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ e : ℕ, 0 < e → ∀ᶠ n in atTop, ∀ ρ, Region e q n ρ →
    |Pin.mean s ρ n 0 - K| ≤ ε

theorem RateCauchy.mean {q : ℕ} {K : ℝ} (v : RateCauchy s q) (y : WidePin s K) :
    UniformMean s K q := by
  intro ε p e b
  obtain ⟨N,g⟩ := v ε p (max e 9) (by omega)
  filter_upwards [eventually_ge_atTop N] with n a
  intro ρ h
  have t : Tendsto (fun i : ℕ => |Pin.mean s ρ n 0 - Pin.mean s (1/i) (i^8) 0|)
      atTop (𝓝 |Pin.mean s ρ n 0 - K|) := (tendsto_const_nhds.sub y).abs
  refine le_of_tendsto t ?_
  filter_upwards [wide_region q,Pin.grow_eight.eventually (eventually_ge_atTop N)] with m w j
  exact g n a _ j ρ _ (region_raise h (le_max_left ..)) (region_raise w (le_max_right ..))

theorem UniformMean.narrow {q : ℕ} {K : ℝ} (v : UniformMean s K q) :
    ∀ᶠ i in atTop, Tendsto (fun n => Pin.mean s (pinRate i n) n 0) atTop (𝓝 K) := by
  filter_upwards [narrow_region q] with i u
  refine Metric.tendsto_nhds.mpr fun ε d => ?_
  filter_upwards [u,v (ε/2) (by positivity) 1 (by decide)] with n w t
  rw [Real.dist_eq]
  exact (t _ w).trans_lt (by linarith)

theorem pin_mean_limit :
    ∀ᶠ s in atTop, ∃ (K : ℝ) (q : ℕ), 0 < K ∧ WidePin s K ∧ UniformMean s K q ∧
      Physical s K ∧ Tendsto (Marks.coeff s) atTop (𝓝 K) ∧ WindowLimit s K := by
  filter_upwards [rate_cauchy,positive_criteria,Pin.diagonal_iff,bern_sampled,window_iff]
    with s l p d a t
  obtain ⟨q,v⟩ := l
  obtain ⟨K,w⟩ := v.wide
  have u := v.mean w
  have k := (p K).1 w
  have ph := (d (fun m => m^8) (Eventually.of_forall fun _ => le_rfl) K).mpr ⟨k,w⟩
  obtain ⟨i,j,e⟩ := (u.narrow.and a.1.limit).exists
  have c : Tendsto (Marks.coeff s) atTop (𝓝 K) := by
    simpa only [sub_sub_cancel,sub_zero] using j.sub e
  exact ⟨K,q,k,w,u,ph,c,(t K).mpr c⟩

end Panel
end Gap.Sync

end PD3
