module

public import PD3.BandBudget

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


variable {C : Chart 3 N G} {q : ℝ} {s : X → X} {f : I → ℝ}
  {T t τ d : ℕ} {good : (I → Bool) → Prop}

open Layout
variable {w u : I → Bool}

theorem quarter_term {a d x : ℝ} (e : 4*a ≤ d) (p : 0 < d) (m : 0 ≤ x) :
    a * (x/d) ≤ x/4 := by
  rw [← mul_div_assoc,div_le_iff₀ p]
  linarith only [mul_le_mul_of_nonneg_right e m]

theorem coupled {X Y U F V P A B W d N Z : ℝ}
    (a : 0 ≤ A) (b : 0 ≤ Y) (u : 0 ≤ U) (m : U ≤ X)
    (p : 0 < d) (q : 0 < N) (h₁ : 4*A ≤ d) (h₂ : 4*(W*B) ≤ d) (h₃ : 8*A*W*B ≤ N)
    (g : X ≤ A * (V + Y + U/d) + Z)
    (l : Y ≤ W * (P*V + B*(V + Y/d + U/N) + V*(F+Z))) :
    X ≤ (2*A + 4*A*W*(P+B+F))*V + (2+4*A*W*V)*Z := by
  have h := quarter_term (a := 2*A*W*B) (by linarith only [h₃]) q u
  have w : 0 ≤ 2*A := by positivity
  linarith only [g,m,mul_nonneg a b,quarter_term h₁ p u,h,
    mul_le_mul_of_nonneg_left l w,mul_le_mul_of_nonneg_left (quarter_term h₂ p b) w]

def absorbs (N d τ : ℕ) (A B : ℝ) :=
  4*A ≤ d ∧ 4*(((τ:ℝ)+1)*B) ≤ d ∧ 8*A*((τ:ℝ)+1)*B ≤ N

def volumeFactor (r d τ : ℕ) (K A B : ℝ) :=
  2*A + 4*A*((τ:ℝ)+1)*((27*K*d)^2+B+localFee r K)

def errorFactor (V : ℝ) (τ : ℕ) (K low A : ℝ) :=
  (2+4*A*((τ:ℝ)+1)*V) * (6*(K*V)^2*(1+K*V/low))

theorem factors_nonneg (V : ℝ) (r d τ : ℕ) {A B : ℝ} (u : 0 ≤ V)
    (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ K) (w : 0 < low) :
    0 ≤ volumeFactor r d τ K A B ∧ 0 ≤ errorFactor V τ K low A := by
  unfold volumeFactor errorFactor localFee
  constructor <;> positivity

namespace Window
variable {D} (C : Chart 3 N G) (v : D.Window G l h K low)
  (a : proper N B J j R r q)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)

include v a b top endp line

theorem current_bound
    (h : absorbs N d τ (wholePrice N B j R r t τ K low) (bandPrice B j R r t τ K low)) :
    (joint D.p).E (D.power f) ≤
      volumeFactor r d τ K (wholePrice N B j R r t τ K low) (bandPrice B j R r t τ K low) * vol X +
      errorFactor (vol X) τ K low (wholePrice N B j R r t τ K low) *
        (joint D.p).prob (fun w => ¬ D.openCloud C B J R r q l w) := by
  have dp : 0 < d := lt_of_lt_of_le (by decide : 0 < 16)
    (a.2.2.2.1.trans (a.2.2.2.2.1.trans line.1))
  have y := coupled (prices_nonneg N B j R r t τ K low).1
    ((joint D.p).nonneg_E (D.totalModes_nonneg G f τ))
    ((joint D.p).nonneg_E (D.largeMode_nonneg f))
    ((joint D.p).mono (D.largeMode_le f)) (by positivity : (0:ℝ) < d)
    (by exact_mod_cast dp.trans_le line.2.1 : (0:ℝ) < N) h.1 h.2.1 h.2.2
    (v.average_whole C a b top endp line) (v.all_scales C a b top endp line)
  unfold volumeFactor errorFactor
  unfold penalty at y
  rwa [mul_assoc (2+_)]

end Window
end Probe
end Gap

end PD3
