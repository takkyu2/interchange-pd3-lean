module

public import PD3.SkewStep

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

theorem square_add (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  linarith only [sq_nonneg (x-y)]

theorem net_size (P : Finset (Point 3 n)) (w : List Bond3) :
    |netWord P w| ≤ 4*(Fintype.card (Point 3 n):ℝ)^2 * (w.length:ℝ)^2 := by
  have u : netWord P w ≤ 2*(wordNet 0 P w + wordNet 1 P w) := by
    simp only [netWord,wordNet,netValue,stepSum,sum_add_distrib]
    exact square_add ..
  rw [abs_of_nonneg (show 0 ≤ netWord P w from sq_nonneg _)]
  linarith only [u, (le_abs_self _).trans (wordNet_bound 0 P w),
    (le_abs_self _).trans (wordNet_bound 1 P w)]

theorem arc_size (P : Finset (Point 3 n)) (w : List Bond3) :
    |arcWord P w| ≤ 8*(Fintype.card (Point 3 n):ℝ)^2 * (w.length:ℝ)^2 := by
  have u : arcWord P w ≤ 2*(wordArcs 0 P w + wordArcs 1 P w) := by
    simp only [arcWord,wordArcs,arcSquares,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun z _ => ?_
    simp only [tailFlow,stepSum,sum_add_distrib]
    exact square_add ..
  rw [abs_of_nonneg (show 0 ≤ arcWord P w from sum_nonneg fun _ _ => sq_nonneg _)]
  linarith only [u, (le_abs_self _).trans (wordArcs_bound 0 P w),
    (le_abs_self _).trans (wordArcs_bound 1 P w)]

theorem tilted_word (hs : 0 < s) (ρ : ℝ) (P : Finset (Point 3 n)) (j k : ℕ) :
    Integrable (fun ω => (ρ * V n * Coarse.unpaid s n true P ω)^j * (Pin.skew s n P 0 1 ω)^k) (law 3 s) ∧
    Tendsto (fun m => (joint (gates n s m)).E fun w =>
      (ρ * tiltedNet s P m w)^j * (tiltedArcs s P m w / V n)^k) atTop
      (𝓝 (∫ ω, (ρ * V n * Coarse.unpaid s n true P ω)^j * (Pin.skew s n P 0 1 ω)^k ∂law 3 s)) := by
  let a := 4*(Fintype.card (Point 3 n):ℝ)^2
  let b := 2*a
  have z : 0 ≤ a := by unfold a; positivity
  have y : 0 ≤ b := by unfold b; positivity
  have v := V_pos n
  have t (w : List Bond3) :
      |(ρ*netWord P w)^j * (arcWord P w / V n)^k| ≤
        ((|ρ| * a)^j * (b/V n)^k) * (w.length:ℝ)^(2*j+2*k) := by
    rw [abs_mul,abs_pow,abs_pow,abs_mul,abs_div,abs_of_pos v]
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (net_size P w) (abs_nonneg ρ)) j)
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (show |arcWord P w| ≤ b * (w.length:ℝ)^2 from (arc_size P w).trans_eq (by unfold b a; ring)) v.le) k)
      (by positivity) (by positivity)).trans_eq ?_
    unfold b a
    rw [pow_add,pow_mul,pow_mul]
    simp only [mul_pow,div_pow]
    ring
  have h := trial_word (n := n) hs (by positivity : 0 ≤ (|ρ| * a)^j * (b/V n)^k)
    (fun w => (ρ*netWord P w)^j * (arcWord P w / V n)^k) t
  have r (ω : Ω) : ρ * netWord P (history s n ω) = ρ * V n * Coarse.unpaid s n true P ω := by
    rw [← net_normalize]
    field_simp
  simp only [r,arcs_normalize,trial,arcs_trial,net_trial] at h
  exact h

theorem tilted_limit (hs : 0 < s) (hp : 0 < p) (b : p ≤ 1) (n : ℕ) (ρ : ℝ) (j k : ℕ) :
    Tendsto (fun m => (lot n s ρ p m).E fun o => slantH ρ o ^ j * slantZ o ^ k)
      atTop (𝓝 (Coarse.momentAt s n true (ρ*V n) j k)) := by
  have h : Tendsto (fun m => (rateLaw (Point 3 n) (gates n s m) (ρ*V n)).E
      (fun o => (ρ*tiltedNet s o.1 m o.2)^j * (tiltedArcs s o.1 m o.2/V n)^k))
      atTop (𝓝 (Coarse.momentAt s n true (ρ*V n) j k)) := by
    unfold Coarse.momentAt rateLaw
    simp only [Coarse.observed_diag,Law.pair_E,vol_eq,mul_div_cancel_right₀ _ (V_pos n).ne']
    exact tendsto_finsetSum univ fun P _ => (tilted_word hs ρ P j k).2.const_mul _
  refine h.congr' ?_
  filter_upwards [(limit_size s).eventually (ge_mem_nhds hp)] with m y
  obtain ⟨u,v,_⟩ := mesh_bounds (tor n) hs m (le_trans y b)
  exact (Conduct.marginal u.le hp (v.trans y) b (gates n s m) (equal_rate hs _ _)
    (ρ*V n) (fun o => (ρ*tiltedNet s o.1 m o.2)^j * (tiltedArcs s o.1 m o.2/V n)^k)).symm

theorem tilted_mean (hs : 0 < s) (hp : 0 < p) (b : p ≤ 1) (n : ℕ) (ρ : ℝ) :
    Tendsto (fun m => (lot n s ρ p m).E slantZ)
      atTop (𝓝 (2*Pin.mean s ρ n 0)) := by
  have u := tilted_limit hs hp b n ρ 0 1
  simp only [Coarse.momentAt,pow_zero,pow_one,one_mul,Coarse.observed_diag,
    mul_div_cancel_right₀ _ (V_pos n).ne',Pin.skew_average hs] at u
  exact u

theorem tilted_four :
    ∀ᶠ s in atTop, ∃ w, Polylog w ∧ ∀ᶠ n in atTop, ∀ ρ p, 0 < p → p ≤ 1 →
      ∀ᶠ m in atTop, (lot n s ρ p m).E (fun o => slantZ o^4) ≤ w n := by
  filter_upwards [costPower_uniform,eventually_gt_atTop 0] with s a hs
  obtain ⟨k,t⟩ := a 3
  have u := (slow_const (eraseRate 3)).mul (slow_log.pow k)
  refine ⟨_,((slow_const 128).mul (u.add u)).add (slow_const 1),?_⟩
  filter_upwards [t] with n h ρ p hp z
  have x := tilted_limit hs hp z n ρ 0 4
  simp only [pow_zero,one_mul] at x
  refine x.eventually (ge_mem_nhds (lt_of_le_of_lt ?_ (lt_add_of_pos_right _ zero_lt_one)))
  simp only [Coarse.momentAt,pow_zero,one_mul,mul_div_cancel_right₀ _ (V_pos n).ne']
  exact ((chooseSet _ ρ).mono fun P => (Coarse.input_four hs P true).2.2.2.trans
    (mul_le_mul_of_nonneg_left (add_le_add (h.2 _).2 (h.2 _).2)
      (by norm_num : (0:ℝ) ≤ 128))).trans_eq (Law.const ..)

end Price
end Gap.Sync

end PD3
