module

public import PD3.ConductVoid
public import PD3.PhysicalDiagonal

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Current MeshLift
namespace Gap.Conduct
open Gap Gap.Wind Marks Pin
set_option synthInstance.maxSize 512
variable {s K p Q : ℝ} {n d m M : ℕ}

theorem mean_floor :
    ∀ᶠ s : ℝ in atTop, ∃ (b : ℝ) (f : ℕ → ℝ), 0 < b ∧ Polylog f ∧
      ∀ᶠ n in atTop, ∀ r ∈ Set.Ioc (0:ℝ) 1, f n ≤ r*V n → b ≤ Pin.mean s r n 0 := by
  filter_upwards [choose_short,snap_reorders,Marks.winding_slow,flux_positive,eventually_gt_atTop 0]
    with s c r w x hs
  obtain ⟨R,k,a,_⟩ := r
  obtain ⟨b,g,bp,lg,hg⟩ := x
  have t : Polylog (fun n => ∫ ω, Phi s n ω ∂law 3 s) := by simpa only [pow_one] using w 1
  obtain ⟨Q,M,h,d,z⟩ := c _ (slow_const 1) k R a
  have l := (h.mul t).abs
  refine ⟨b/2,_,half_pos bp,lg.abs.add ((slow_const (4/b)).mul l),?_⟩
  simp only [one_mul] at z
  filter_upwards [hg,d,z.eventually (ge_mem_nhds (by positivity : 0 < b/4))] with n f i v
  intro p hp j
  let m := ∫ ω, Phi s n ω ∂law 3 s
  change |g n| + 4/b * |Q n*m| ≤ p * V n at j
  have y : g n ≤ p * V n := (le_abs_self _).trans
    ((le_add_of_nonneg_right (by positivity : 0 ≤ 4/b * |Q n*m|)).trans j)
  have o : 4/b * (Q n*m) ≤ p * V n :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans j)
  have a₁ := f _ y hp.2
  have a₂ := void_cap hs hp i.1 i.2.2
  have a₃ : Q n * (1/(p*V n)) * m ≤ b/4 := by
    rw [mul_right_comm,← mul_div_assoc,mul_one,div_le_iff₀ (mul_pos hp.1 (V_pos n))]
    rw [div_mul_eq_mul_div,div_le_iff₀ bp] at o
    linarith
  unfold m at a₃
  linarith only [v,a₁,a₂,a₃]

theorem lower_transfer {f g : ℕ → ℝ} {a : ℝ} (p : 0 < a)
    (h : ∀ᶠ n in atTop, a ≤ f n) (t : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, a/2 ≤ g n := by
  filter_upwards [h,t.eventually (ge_mem_nhds (half_pos p))] with n u v
  linarith

theorem two_scales :
    ∀ᶠ s : ℝ in atTop, ∃ b : ℝ, 0 < b ∧
      (∀ᶠ n in atTop, b ≤ Marks.coeff s n) ∧
      (∀ᶠ q in atTop, ∀ᶠ n in atTop, b ≤ Pin.mean s (pinRate q n) n 0) ∧
      (∀ᶠ m : ℕ in atTop, b ≤ Pin.mean s (1/m) (m^8) 0) ∧
      (∀ᶠ m : ℕ in atTop, b ≤ Abel.geometric (rawSecond s) m) := by
  filter_upwards [mean_floor,bern_sampled,Pin.diagonal_compare] with s f w d
  obtain ⟨a,u,e,l,k⟩ := f
  have v : ∀ᶠ q in atTop, ∀ᶠ n in atTop, a ≤ Pin.mean s (pinRate q n) n 0 := by
    filter_upwards [logRank_large l] with q r
    filter_upwards [r,k,rate_mem q] with n rr g p
    exact g _ p (by rw [pinRate,div_mul_cancel₀ _ (V_pos n).ne']; exact rr)
  have o : ∀ᶠ m : ℕ in atTop, m^8 ≤ m^8 := Eventually.of_forall fun _ => le_rfl
  obtain ⟨z,b⟩ := Pin.diagonal_window o
  have y : ∀ᶠ m : ℕ in atTop, a ≤ Pin.mean s (1/m) (m^8) 0 := by
    filter_upwards [b,z.eventually l.lt_side,z.eventually k] with m j i t
    exact t _ j.1 ((le_abs_self _).trans (i.le.trans j.2))
  obtain ⟨q,h,p⟩ := (v.and w.1.limit).exists
  refine ⟨a/2,half_pos e,lower_transfer e h p,?_,?_,lower_transfer e y (d _ o)⟩
  · exact v.mono fun _ h => h.mono fun _ r => (half_le_self e.le).trans r
  exact y.mono fun _ r => (half_le_self e.le).trans r

end Gap.Conduct

end PD3
