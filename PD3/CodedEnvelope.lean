module

public import PD3.Receipt
public import PD3.ShortCrest

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Gap Gap.Wind Pin TraceArc MarkedCurrent PD3.Dyadic Real
set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {s ε L H : ℝ} {n r : ℕ} {ω : Ω} {σ : State n}

def oneMove (n : ℕ) := rangeStep n / √(V n)
def value (n : ℕ) (x y : Point 3 n) := oneMove n * decode n (rangeStep n) x y
def mass (n : ℕ) (_ _ : Point 3 n) := 1 / V n

theorem move_pos (n : ℕ) : 0 < oneMove n :=
  div_pos (step_pos n) (sqrt_pos.mpr (V_pos n))

theorem value_le (x y : Point 3 n) : |value n x y| ≤ oneMove n := by
  rw [value,abs_mul,abs_of_pos (move_pos n)]
  exact mul_le_of_le_one_right (move_pos n).le (decode_unit n (step_pos n) ..)

theorem mass_le (x y : Point 3 n) : |mass n x y| ≤ 1 / V n :=
  le_of_eq (abs_of_pos (one_div_pos.mpr (V_pos n)))

theorem mass_paid (σ : State n) (x : Point 3 n) (t : ℕ) :
    paid σ (flow σ (mass n)) x t = t / V n := by
  simp [paid,flow,mass,div_eq_mul_inv]

theorem mass_range (σ : State n) (r : ℕ) :
    BoundedSums σ r (mass n) (r / V n) := by
  intro x t u _
  rw [mass_paid,abs_of_nonneg (div_nonneg (by positivity) (V_pos n).le)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast u) (V_pos n).le

def within (σ : State n) (x : Point 3 n) (t : ℕ) :=
  if Long σ x (t-1) then |paid σ (flow σ (value n)) x t| else 0

def cap (r : ℕ) (σ : State n) :=
  univ.sup' univ_nonempty fun x => (range (r+1)).sup' (included r) (within σ x)

theorem cap_range (σ : State n) (r : ℕ) : BoundedSums σ r (value n) (cap r σ) := by
  intro x t u h
  have e : |paid σ (flow σ (value n)) x t| = within σ x t := by simp [within,h]
  rw [e]
  exact (le_sup' (within σ x) (mem_range.mpr (Nat.lt_succ_of_le u))).trans
    (le_sup' (fun z => (range (r+1)).sup' (included r) (within σ z)) (mem_univ x))

theorem cap_nn (r : ℕ) (σ : State n) : 0 ≤ cap r σ := by
  let x : Point 3 n := Classical.arbitrary _
  exact (abs_nonneg _).trans (cap_range σ r x 0 (by omega) (fun i e => by omega))

theorem cap_le {d : ℝ} (p : 0 ≤ d) (q : BoundedSums σ r (value n) d) : cap r σ ≤ d := by
  refine sup'_le _ _ fun x _ => sup'_le _ _ fun t u => ?_
  rw [within]
  split
  · exact q x t (Nat.le_of_lt_succ (mem_range.mp u)) ‹_›
  exact p

theorem cap_volume (r : ℕ) (σ : State n) : cap r σ ≤ (r:ℝ)*oneMove n := by
  have := move_pos n
  apply cap_le (by positivity)
  intro x t u _
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun _ _ => value_le ..).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast u) this.le

theorem value_paid (z : peak s n 0 ω ≤ rangeStep n) (x : Point 3 n) (t : ℕ) :
    paid (physical s n ω) (flow (physical s n ω) (value n)) x t =
      (S s n ω x.val t 0:ℝ) / √(V n) := by
  have e := read_paid (step_short n) z x t
  unfold sumTo paid at e
  unfold paid flow value
  rw [← mul_sum,e,oneMove]
  field_simp [(step_pos n).ne']

theorem cap_true (z : peak s n 0 ω ≤ rangeStep n) (r : ℕ) :
    cap r (physical s n ω)^2 ≤ shortCrest s n r ω := by
  have p := sqrt_pos.mpr (V_pos n)
  have a : cap r (physical s n ω) ≤ shortMax s n r 0 ω / √(V n) := by
    have a : 0 ≤ shortMax s n r 0 ω := by
      obtain ⟨_,_,_,_,e⟩ := short_eq s n r 0 ω
      rw [e]; exact abs_nonneg _
    apply cap_le (div_nonneg a p.le)
    intro x t u v
    rw [value_paid z,abs_div,abs_of_pos p]
    exact div_le_div_of_nonneg_right
      (le_shortMax _ _ _ _ _ x.property (le_min u ((actual_time ..).mp v))) p.le
  apply (pow_le_pow_left₀ (cap_nn ..) a 2).trans_eq
  rw [div_pow,sq_sqrt (V_pos n).le,shortCrest]

theorem move_sq (n : ℕ) : oneMove n ^ 2 * sideR n = 1 / 9 := by
  rw [oneMove,div_pow,sq_sqrt (V_pos n).le,vol_cube,rangeStep]
  field_simp [(sideR_pos n).ne']
  ring

theorem move_small : PowerDecay oneMove := by
  refine ⟨2,by decide,Eventually.of_forall fun n => ?_⟩
  rw [sq_abs,move_sq]; norm_num

theorem move_one (n : ℕ) : oneMove n ≤ 1 := by
  by_contra! h
  nlinarith [move_sq n,mul_le_mul_of_nonneg_left (sideR_ge n) (sq_nonneg (oneMove n))]

theorem cap_price (hs : 0 < s) (z : logSide n ^ 2 ≤ rangeStep n) (a : (r:ℝ) ≤ V n) :
    (spatialLaw s n).E (cap r) ^ 2 ≤ (∫ ω, shortCrest s n r ω ∂law 3 s) +
      V n ^ 2 * ∫ ω, largeLeg s n ω ∂law 3 s := by
  have t : Integrable (shortCrest s n r) (law 3 s) := by
    simpa using short_int_pow hs n r 0
  refine (Probe.mean_sq _ _).trans ?_
  rw [spatial_E,← integral_const_mul,← integral_add t ((large_int s n).const_mul _)]
  refine integral_mono (state_integrable s n (fun σ => cap r σ ^ 2))
    (t.add ((large_int s n).const_mul _)) fun ω => ?_
  rcases le_or_gt (peak s n 0 ω) (logSide n^2) with v|v
  · exact (cap_true (v.trans z) r).trans (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) (large_nn ..)))
  rw [largeLeg,ind_true v,mul_one]
  exact le_add_of_nonneg_of_le (short_bounds ..).1 (pow_le_pow_left₀ (cap_nn ..)
    ((cap_volume ..).trans ((mul_le_of_le_one_right (by positivity) (move_one n)).trans a)) 2)

end Marks

end PD3
