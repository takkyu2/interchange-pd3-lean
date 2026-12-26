module

public import PD3.PriceReveal
public import PD3.BernPower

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

variable {j k : ℕ}

def testMoment (s ρ : ℝ) (n j k : ℕ) :=
  (chooseSet (Point 3 n) ρ).E fun P =>
    ∫ ω, (ρ*actualNet s 0 P ω)^j * costAt s n P ω^k ∂law 3 s

theorem mark_eq (s : ℝ) (P : Finset (Point 3 n)) (ω : Ω) :
    actualArcs s 0 P ω / V n = costAt s n P ω := by
  rw [costAt,Pin.fixed_quad]
  rfl

theorem mixed_word (hs : 0 < s) (ρ : ℝ) (P : Finset (Point 3 n)) (j k : ℕ) :
    Integrable (fun ω => (ρ * actualNet s 0 P ω)^j * (costAt s n P ω)^k) (law 3 s) ∧
    Tendsto (fun m => (joint (gates n s m)).E fun w =>
      (ρ * trialNet s 0 P m w)^j * (trialArcs s 0 P m w / V n)^k) atTop
      (𝓝 (∫ ω, (ρ * actualNet s 0 P ω)^j * (costAt s n P ω)^k ∂law 3 s)) := by
  let a := (Fintype.card (Point 3 n):ℝ)^2
  let b := 2*a
  have z : 0 ≤ a := sq_nonneg _
  have y : 0 ≤ b := by unfold b; positivity
  have v := V_pos n
  have t (w : List Bond3) :
      |(ρ*wordNet 0 P w)^j * (wordArcs 0 P w / V n)^k| ≤
        ((|ρ| * a)^j * (b/V n)^k) * (w.length:ℝ)^(2*j+2*k) := by
    rw [abs_mul,abs_pow,abs_pow,abs_mul,abs_div,abs_of_pos v]
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (wordNet_bound 0 P w) (abs_nonneg ρ)) j)
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (wordArcs_bound 0 P w) v.le) k)
      (by positivity) (by positivity)).trans_eq ?_
    unfold b a
    rw [pow_add,pow_mul,pow_mul]
    simp only [mul_pow,div_pow]
    ring
  have h := trial_word (n := n) hs (by positivity : 0 ≤ (|ρ| * a)^j * (b/V n)^k)
    (fun w => (ρ*wordNet 0 P w)^j * (wordArcs 0 P w / V n)^k) t
  simp only [net_history,arcs_history,mark_eq,trial,trialArcs_eq,trialNet_eq] at h
  exact h

theorem mixed_limit (hs : 0 < s) (hp : 0 < p) (b : p ≤ 1) (n : ℕ) (ρ : ℝ) (j k : ℕ) :
    Tendsto (fun m => (lot n s ρ p m).E fun o => trialH ρ o ^ j * trialZ o ^ k)
      atTop (𝓝 (testMoment s ρ n j k)) := by
  have h : Tendsto (fun m => (rateLaw (Point 3 n) (gates n s m) (ρ*V n)).E
      (fun o => (ρ*trialNet s 0 o.1 m o.2)^j * (trialArcs s 0 o.1 m o.2/V n)^k))
      atTop (𝓝 (testMoment s ρ n j k)) := by
    unfold testMoment rateLaw
    simp only [Law.pair_E,vol_eq,mul_div_cancel_right₀ _ (V_pos n).ne']
    exact tendsto_finsetSum univ fun P _ => (mixed_word hs ρ P j k).2.const_mul _
  refine h.congr' ?_
  filter_upwards [(limit_size s).eventually (ge_mem_nhds hp)] with m y
  obtain ⟨u,v,_⟩ := mesh_bounds (tor n) hs m (le_trans y b)
  exact (Conduct.marginal u.le hp (v.trans y) b (gates n s m) (equal_rate hs _ _)
    (ρ*V n) (fun o => (ρ*trialNet s 0 o.1 m o.2)^j * (trialArcs s 0 o.1 m o.2/V n)^k)).symm

theorem trial_four_bound :
    ∀ᶠ s in atTop, ∃ w, Polylog w ∧ ∀ᶠ n in atTop, ∀ ρ p, 0 < p → p ≤ 1 →
      ∀ᶠ m in atTop, (lot n s ρ p m).E (fun o => trialZ o^4) ≤ w n := by
  filter_upwards [costPower_uniform,eventually_gt_atTop 0] with s a hs
  obtain ⟨k,t⟩ := a 3
  refine ⟨_,((slow_const (eraseRate 3)).mul (slow_log.pow k)).add (slow_const 1),?_⟩
  filter_upwards [t] with n h ρ p hp z
  have x := mixed_limit hs hp z n ρ 0 4
  simp only [pow_zero,one_mul] at x
  refine x.eventually (ge_mem_nhds (lt_of_le_of_lt ?_ (lt_add_of_pos_right _ zero_lt_one)))
  simp only [testMoment,pow_zero,one_mul]
  exact ((chooseSet _ ρ).mono fun P => (h.2 P).2).trans_eq (Law.const ..)

end Price
end Gap.Sync

end PD3
