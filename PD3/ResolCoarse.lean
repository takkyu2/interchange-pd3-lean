module

public import PD3.ResolBreak

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


open Current.Resol

open Layout

theorem coarse_algebra {Y U E F V W B N d a R Q P M : ℝ}
    (n : 1 ≤ N) (m : 1 ≤ d) (p : 0 < a) (t : 4*(W*B) ≤ a) (i : 0 ≤ W) (j : 0 ≤ B)
    (b : 0 ≤ Y) (u : 0 ≤ U) (v : U ≤ F*V + E*R)
    (h : Y ≤ W*(P*V + B*(V+Y/a+U/N) + V*(M + Q*R))) :
    V + Y + U/d ≤ (1+F + 2*W*(P+B+M+B*F))*V + (E+2*W*(B*E + V*Q))*R := by
  have z := (div_le_self u n).trans v
  linarith only [quarter_term t p b,div_le_self u m,h,v,b,
    mul_le_mul_of_nonneg_left z (mul_nonneg i j)]

def coarse (r τ h : ℕ) (K A B : ℝ) :=
  let F := volumeFactor r h τ K A B
  1+F + 2*((τ:ℝ)+1)*((27*K*h)^2+B+localFee r K+B*F)

def coarseRisk (V : ℝ) (τ : ℕ) (K low A B : ℝ) :=
  let E := errorFactor V τ K low A
  let Q := 6*(K*V)^2*(1+K*V/low)
  E + 2*((τ:ℝ)+1)*(B*E + V*Q)

theorem coarse_nn {V A B : ℝ} (r τ h : ℕ) (a : 0 ≤ A) (b : 0 ≤ B)
    (v : 0 ≤ V) (n : 0 ≤ K) (p : 0 < low) :
    0 ≤ coarse r τ h K A B ∧ 0 ≤ coarseRisk V τ K low A B := by
  unfold coarse coarseRisk
  have u := (factors_nonneg V r h τ v a b n p).1
  have z := (factors_nonneg V r h τ v a b n p).2
  unfold localFee
  constructor <;> dsimp <;> positivity

variable {q : ℝ} {f : I → ℝ} {t τ d k T i : ℕ}

def volumeCost (N B j R r t τ i : ℕ) (K low : ℝ) :=
  coarse r τ i K (wholePrice N B j R r t τ K low) (bandPrice B j R r t τ K low)

def volumeRisk (V : ℝ) (N B j R r t τ : ℕ) (K low : ℝ) :=
  coarseRisk V τ K low (wholePrice N B j R r t τ K low) (bandPrice B j R r t τ K low)

def fitsCoarse (N B j R r t τ i : ℕ) (K low : ℝ) :=
  r ≤ i ∧ absorbs N i τ (wholePrice N B j R r t τ K low) (bandPrice B j R r t τ K low)

namespace Window
variable {D} (v : D.Window G l h K low)

theorem control (C : Chart 3 N G) (a : proper N B J j R r q)
    (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
    (line : D.PinSpan G N r d) (small : fitsCoarse N B j R r t τ i K low) (ii : i ≤ d)
    (v : D.Window G l h K low) :
    let μ := joint D.p
    vol X + μ.E (D.totalModes G f τ) + μ.E (D.largeMode f)/d ≤
      volumeCost N B j R r t τ i K low * vol X +
      volumeRisk (vol X) N B j R r t τ K low *
        μ.prob (fun w => ¬D.openCloud C B J R r q l w) := by
  intro μ
  have u := line.weaken small.1 ii
  have ip : 0 < i := lt_of_lt_of_le (by decide : 0 < 16)
    (a.2.2.2.1.trans (a.2.2.2.2.1.trans small.1))
  have k := (μ.mono (D.largeMode_le f)).trans (v.current_bound C a b top endp u small.2)
  have n := prices_nonneg N B j R r t τ K low
  refine coarse_algebra
    (by exact_mod_cast (Nat.succ_le_of_lt ip).trans u.2.1 : (1:ℝ) ≤ N)
    (by exact_mod_cast (Nat.succ_le_of_lt ip).trans ii : (1:ℝ) ≤ d)
    (Nat.cast_pos.mpr ip) small.2.2.1 (by positivity) n.2
    (μ.nonneg_E (D.totalModes_nonneg G f τ)) (μ.nonneg_E (D.largeMode_nonneg f)) k
    (v.all_scales C a b top endp u)

end Window


def bulkPrice (N B j R r t τ i : ℕ) (K low : ℝ) :=
  restored N B j R r t τ K low * volumeCost N B j R r t τ i K low

def bulkRisk (V : ℝ) (N B j R r t τ : ℕ) (K low : ℝ) :=
  restored N B j R r t τ K low * volumeRisk V N B j R r t τ K low +
    V * restoreFee V K (Layout.ceiling B j R r t K low) * (1+2*K*V/low)

theorem volume_nn (V : ℝ) (N B j R r t τ i : ℕ) (n : 0 ≤ K) (p : 0 < low) (v : 0 ≤ V) :
    0 ≤ volumeCost N B j R r t τ i K low ∧ 0 ≤ volumeRisk V N B j R r t τ K low := by
  have u := prices_nonneg N B j R r t τ K low
  exact coarse_nn r τ i u.1 u.2 v n p

theorem bulk_nn (V : ℝ) (N B j R r t τ i : ℕ) (n : 0 ≤ K) (p : 0 < low) (v : 0 ≤ V) :
    0 ≤ bulkPrice N B j R r t τ i K low ∧ 0 ≤ bulkRisk V N B j R r t τ K low := by
  obtain ⟨a,b⟩ := volume_nn V N B j R r t τ i n p v
  have y := restore_nn N B j R r t τ n low
  unfold bulkPrice bulkRisk restoreFee
  constructor <;> positivity

theorem bulk_combine {Y A V P U E Z L F : ℝ} (k : ℕ) (n : 0 ≤ A) (e : 0 ≤ E) (p : 0 ≤ P)
    (b : Y ≤ A / 2^k * U + Z + L*P + F) (h : U ≤ V + E*P) :
    Y ≤ A * V / 2^k + Z + (A*E + L)*P + F := by
  have j : A / 2^k ≤ A := div_le_self n (one_le_pow₀ (by norm_num))
  rw [mul_comm A V,mul_div_assoc]
  linarith only [b,mul_le_mul_of_nonneg_left h (div_nonneg n (by positivity : 0 ≤ (2:ℝ)^k)),
    mul_le_mul_of_nonneg_right j (mul_nonneg e p)]


end Probe
end Gap

end PD3
