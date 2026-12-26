module

public import PD3.BandDecay
public import PD3.Growing

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Probe Current.Resol Real
variable {a x y z v ε γ K : ℝ} {i j h : ℤ} {A H O r : ℕ}

open Canopy Wind
variable {B k J : ℕ} {δ u : ℝ}

open Probe.Layout
variable {ρ : ℝ}

def markCut (A : ℕ) := limitCut (A^80)
def upper (n A : ℕ) := topCut (V n) A

theorem cut_range (h : 1000 ≤ (A:ℝ)) (b : (A:ℝ)^401 ≤ sideR n) :
    16*A^400 ≤ side n ∧ (A:ℝ) ≤ sideR n ∧ (A:ℝ)^400 ≤ V n := by
  have p : 1 ≤ (A:ℝ) := le_trans (by norm_num) h
  have t := (pow_le_pow_right₀ p (show 400 ≤ (401:ℕ) by decide)).trans b
  refine ⟨?_,(le_self_pow₀ p (by decide : 401 ≠ 0)).trans b,t.trans (sideR_le_vol n)⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  rw [pow_succ'] at b
  exact (mul_le_mul_of_nonneg_right (show (16:ℝ) ≤ A by linarith)
    (by positivity : 0 ≤ (A:ℝ)^400)).trans b

theorem residual_bound :
    ∀ᶠ s : ℝ in atTop, ∃ q : ℕ, ∀ᶠ n in atTop, ∀ A : ℕ,
      logSide n ^ q ≤ A → (A:ℝ)^401 ≤ sideR n →
      markCut A ≤ upper n A ∧ ∀ ρ : ℝ, 0 ≤ ρ → (A:ℝ)^400 ≤ ρ*V n →
        residual s ρ n (markCut A) (upper n A) ≤ (A:ℝ)^(-74:ℤ) := by
  let B := max (max 100000 (81^4*320^2)) (8^111)
  have b : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have a : Ample B := (le_max_right ..).trans (le_max_left ..)
  filter_upwards [Gap.adapt b a (le_max_right ..),eventually_ge_atTop 1] with s o z
  obtain ⟨P,u,δ,hs,dt,cost⟩ := o
  have h : 0 < s := zero_lt_one.trans_le z
  have sz : 16 ≤ B^P.n := by
    have e : (16:ℝ) ≤ (↑(B^P.n:ℕ):ℝ) := by linarith only [z,cost.2.2.2.1]
    exact_mod_cast e
  have hd := cost.2.1
  obtain ⟨q,th⟩ := thresholds B P.n h P.a
  refine ⟨q,?_⟩
  filter_upwards [level_ok b P.a,tune_large b P.a h sz,th,
    tiny rapid_threshold,
    tiny (rapid_depth B (B^P.n) ((u^104)^2)),tiny (rapid_invalid h hd)] with n g tune ht y f j
  intro A l t
  obtain ⟨x₀,l₁,_,l₃,l₄,_,l₆,_⟩ := ht A l
  have m (v : ℝ) (hl : |v| ≤ A) := (le_abs_self _).trans hl
  have h₀ := m _ x₀
  obtain ⟨z₀,r₀,hv⟩ := cut_range h₀ t
  obtain ⟨cut,mul₁,mul₂⟩ := topCut_bounds h₀ (A := A) rfl hv (m _ l₄)
  refine ⟨cut,?_⟩
  intro ρ p hp
  have c : (spanRadius B P.n n:ℝ) ≤ A := (Nat.cast_le.mpr tune.2.2.1).trans (m _ l₃)
  have eq : (A:ℝ)^400 ≤ (↑(A^400:ℕ):ℝ) := by push_cast; exact le_rfl
  obtain ⟨_,_,_,dr,dn⟩ := space_limits h₀ (A := A) rfl eq z₀ c
  obtain ⟨level,_,_,_,pos,small,tp,_⟩ := tune
  have ret := return_bound g.1 P g.2 dt cost hs tp level sz pos small dr dn mul₁ mul₂ cut
  have k₂ : Size A (anchorLoss B (Wind.offset P.n (testLevel n)) (B^P.n)
      (spanRadius B P.n n) (fineLevel n) (32*s/thinning n) (thinning n)) 1 :=
    ⟨le_trans (by norm_num) h₀,by rw [zpow_one]; exact l₆⟩
  exact (mass_estimate h₀ rfl cut (miss_small h₀ hp p) k₂ (f _ h₀ r₀) (j _ h₀ r₀)
    (y _ h₀ r₀) (by linarith only [m _ l₁,tests_pos n]) ret).le


def aux (e A : ℕ) := A^e-3

theorem aux_side {e : ℕ} (p : 0 < e) (h : 3 ≤ A) :
    side (aux e A) = A^e := by
  have f := h.trans (le_self_pow₀ (show 1 ≤ A by omega) p.ne')
  exact Nat.sub_add_cancel f

theorem aux_top {e : ℕ} (p : 0 < e) : Tendsto (aux e) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a+3)] with A h
  have f := h.trans (le_self_pow₀ (show 1 ≤ A by omega) p.ne')
  unfold aux
  omega

theorem aux_logs {e : ℕ} (p : 0 < e) (q : ℕ) :
    ∀ᶠ A in atTop, logSide (aux e A)^q ≤ A := by
  have u := (slow_const 2).mul (((slow_const e).mul slow_log).pow q)
  filter_upwards [eventually_ge_atTop 3,u.lt_side] with A h v
  have a : (3:ℝ) ≤ A := by exact_mod_cast h
  have w : (1:ℝ) ≤ A := by linarith
  have z : (A:ℝ) ≤ sideR A := by unfold sideR side; push_cast; linarith
  have m : logSide (aux e A) ≤ e*logSide A := by
    unfold logSide
    rw [sideR,aux_side p h,Nat.cast_pow,log_pow]
    exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) z) (Nat.cast_nonneg _)
  have y : 0 ≤ logSide (aux e A) := log_nonneg (by linarith [sideR_ge (aux e A)])
  have b := (le_abs_self _).trans v.le
  have t : sideR A ≤ 2*(A:ℝ) := by unfold sideR side; push_cast; linarith
  exact (pow_le_pow_left₀ y m q).trans (by linarith only [b,t])


end CurrentBand
end Gap

end PD3
