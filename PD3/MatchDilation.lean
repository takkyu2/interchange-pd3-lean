module

public import PD3.MatchSigned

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

open Canopy
variable {β δ ε γ η a : ℝ} {h k : ℕ}

theorem scaled_quartic (f : ℕ → ℝ) (h : Tendsto f atTop atTop)
    (a b c d e g t : ℝ) :
    Tendsto (fun i => (1/f i^5) * (a + (b*f i+c) * (d*f i+e)^3 * g + t))
      atTop (𝓝 0) := by
  let F (y : ℝ) := y^5*a + y*(b+c*y)*(d+e*y)^3*g + y^5*t
  have q : Continuous F := by unfold F; fun_prop
  have p := (q.tendsto 0).comp (tendsto_inv_atTop_zero.comp h)
  rw [show F 0 = 0 by simp [F]] at p
  refine p.congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with i u
  dsimp only [comp_apply,F]
  field_simp

def truncError (h : ℕ) := 1/((2:ℝ)^h)^5
def fluxError (A : Setup) (k : ℕ) := 1/((A.B:ℝ)^k)^5

theorem expense_limit (A : Setup) (s β : ℝ) :
    Tendsto (fun h => truncError h * expense A s β (spanAt h)) atTop (𝓝 0) := by
  have u := scaled_quartic (fun i => (2:ℝ)^i)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)) (5*(clockCost s A.p 2+1))
    8 8 4 3 (β+clockCost s A.p 8+1) ((2+4/A.p)*(4*β))
  refine u.congr' (Eventually.of_forall fun i => ?_)
  simp only [expense,volume_eq,truncError,spanAt]
  push_cast
  ring

theorem flow_limit (b : 1 < A.B) (s β : ℝ) :
    Tendsto (fun k => fluxError A k * flowBound A s β k) atTop (𝓝 0) := by
  let d : ℝ := ↑(factor A.B) * (A.B:ℝ)^A.r * A.B
  have u := scaled_quartic (fun i => (A.B:ℝ)^i)
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast b))
    0 (4*d) 68 (2*d) 33 (2*β+2^8*clockCost s A.p 8+3) 0
  refine u.congr' (Eventually.of_forall fun i => ?_)
  simp only [fluxError,flowBound,volume_eq,aperture,Canopy.width,d]
  push_cast
  rw [pow_succ (A.B:ℝ) i]
  ring

def indexScale (A : Setup) (k : ℕ) := (25 * A.B) * k

def expenseBase (A : Setup) := ((2:ℝ)^(25*A.B))^41

theorem scale_top (b : 1 < A.B) : Tendsto (indexScale A) atTop atTop := by
  refine tendsto_atTop.2 fun i => ?_
  filter_upwards [eventually_ge_atTop i] with k d
  have : 0 < 25*A.B := by omega
  exact d.trans (Nat.le_mul_of_pos_left k this)

theorem exponent_ok (b : 1 < A.B) (k : ℕ) (p : 0 < γ) (g : γ ≤ 1) :
    γ^2 / 2^(2 * indexScale A k) ≤ fluxError A k ^ 10 := by
  have w : (A.B:ℝ) ≤ 2^A.B := by exact_mod_cast (Nat.lt_two_pow_self (n := A.B)).le
  have e : 0 < (A.B:ℝ) := by exact_mod_cast (by omega : 0 < A.B)
  have x : ((A.B:ℝ)^k)^50 ≤ 2^(2*indexScale A k) := by
    refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ e.le w k) 50).trans_eq ?_
    rw [← pow_mul,← pow_mul]
    unfold indexScale
    ring_nf
  rw [fluxError,div_pow,one_pow,← pow_mul]
  exact (div_le_div_of_nonneg_right (pow_le_one₀ p.le g) (by positivity)).trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity) x)

theorem base_one (A : Setup) : 1 ≤ expenseBase A :=
  one_le_pow₀ (one_le_pow₀ (by norm_num))

theorem base_loss (b : 1 < A.B) :
    ∀ᶠ k in atTop, allowance (expenseBase A) / expenseBase A ^ k ≤
      truncError (indexScale A k) ^ 8 / 4 := by
  have y := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp (scale_top b)
  filter_upwards [y.eventually (eventually_ge_atTop (4*allowance (expenseBase A)))] with k e
  let T := (2:ℝ)^(indexScale A k)
  have p : 0 < T := by unfold T; positivity
  have r : expenseBase A ^ k = T^41 := by
    unfold expenseBase T indexScale
    rw [← pow_mul,← pow_mul,← pow_mul]
    ring_nf
  rw [r,truncError,div_pow,one_pow,← pow_mul _ 5 8]
  change _ / T^41 ≤ 1/T^40/4
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ T 40]
  exact (show allowance (expenseBase A)*(T^40*4) = T^40 * (4 * allowance (expenseBase A)) by ring).trans_le
    (mul_le_mul_of_nonneg_left e (by positivity))

end Panel
end Gap.Sync

end PD3
