module

public import PD3.ResolSigned
public import PD3.ResolBand
public import PD3.MeanBudget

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

def returnCost (good : (I → Bool) → Prop) (f : I → ℝ) (φ : X → ℝ) (Q u : ℝ) :=
  chargeCost D.C₀.wiring D.p D.P good (D.test f φ) D.w +
    (predictor D.C₀.wiring D.p D.P good (D.test f φ) D.w - clamp Q u)^2

def shortField (h : I → Bool) (k : ℕ) (f : I → ℝ) (φ : X → ℝ)
    (good : (I → Bool) → Prop) :=
  excluded D.C₀.wiring D.p D.P good (D.test f φ) D.w + Layout.earlyTrace D h k f φ


variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  {t k : ℕ} {β M : ℝ} {x y : I × X}

variable {d τ T : ℕ} {f : I → ℝ}
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)

def ceiling (B j R r t : ℕ) (K low : ℝ) :=
  729*K*(2*(r:ℝ)+1) + |tentCost B j R r t K low|

theorem ceiling_nonneg (B j R r t : ℕ) (n : 0 ≤ K) (low : ℝ) :
    0 ≤ ceiling B j R r t K low := by unfold ceiling; positivity

theorem ceiling_tent (B j R r t : ℕ) (n : 0 ≤ K) (low : ℝ) :
    tentCost B j R r t K low ≤ ceiling B j R r t K low :=
  (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))

include a v b top line
theorem trusted_one (e : 16*T ≤ N) (j₀ : T ≤ 2^t) (i : d ≤ T) (x : X) (k : ℕ)
    {good : (I → Bool) → Prop} (m : intact h good D.w) (u : ℝ) :
    let φ := Tent.weight G T x
    let Q := ceiling B j R r t K low
    D.returnCost good f φ Q u ≤
      longPrice B j R r t K low * D.testCost f φ +
      8*Q * |midTrace D h N k f φ| +
      6 * (D.shortField h k f φ good - u)^2 := by
  intro φ Q
  let g := D.test f φ
  let S := excluded D.C₀.wiring D.p D.P good g D.w
  let F := D.flow f φ
  let A := traceWith D.bare D.p g (kernel D.bare D.p D.cut D.base (rate N))
  let H := traceWith D.bare D.p g (D.res h (rate N))
  have p := a.fixed line
  have j₁ := a.trace_bound v top p (mask D.unmarked g)
  have j₂ := a.res_trace v top p (mask D.unmarked g)
  rw [D.masked_trace v.active,← v.trace_mask] at j₁
  rw [res_mask v,← v.trace_mask] at j₂
  have d₁ := (a.span_pos line).trans_le i
  have g₁ : |S + A| ≤ Q := (abs_add_le ..).trans (add_le_add
    ((excluded_abs ..).trans (v.small_loss a b m.2 d₁ (line.1.trans i) x))
    ((a.tent_bound v top p b x e j₀ d₁).trans (le_abs_self _)))
  have z := clamp_cost g₁ (S+F) (S+H) (S + earlyTrace D h k f φ) u
  simp only [add_sub_add_left_eq_sub] at z
  simp only [returnCost,chargeCost,predictor,refFlow,selected,
    ind_true (accept_self v.active m.1),one_mul]
  change D.testCost f φ + (S + F - clamp Q u)^2 ≤ _
  have n := D.testCost_nonneg f φ
  have u₁ := mul_le_mul_of_nonneg_left (le_abs_self (delayCost B j R r t K low)) n
  have w := mul_le_mul_of_nonneg_left (le_abs_self (late B j R r t K low)) n
  unfold shortField midTrace longPrice
  change (F-A)^2 ≤ D.testCost f φ * _ at j₁
  change (F-H)^2 ≤ D.testCost f φ * _ at j₂
  unfold earlyTrace at z ⊢
  unfold F A H S g at *
  linarith only [j₁,j₂,z,u₁,w,n,mul_nonneg (abs_nonneg (late B j R r t K low)) n,
    mul_nonneg (abs_nonneg (delayCost B j R r t K low)) n]


def restoreFee (V K Q : ℝ) := 3*(K*V)^2 + 9*Q^2

omit a v b top line in
theorem rough_scalar {L E F A B M Q : ℝ} (x : (F-A)^2 ≤ L*E) (n : 0 ≤ E) (y : |A| ≤ Q)
    (z : |B| ≤ M) (u : ℝ) :
    E + (B+F-clamp Q u)^2 ≤
      (3 + 16*|L|)*E + (3*M^2 + 9*Q^2) := by
  have q := (abs_nonneg _).trans y
  have j := pow_le_pow_left₀ (abs_nonneg _) (clamp_bound q u) 2
  have h := pow_le_pow_left₀ (abs_nonneg _) y 2
  have k := pow_le_pow_left₀ (abs_nonneg _) z 2
  rw [sq_abs] at j h k
  linarith only [x,n,h,j,k,sq_nonneg (B-F),sq_nonneg (B+clamp Q u),
    sq_nonneg (F+clamp Q u),sq_nonneg (F-2*A),
    mul_le_mul_of_nonneg_right (le_abs_self L) n,mul_nonneg (abs_nonneg L) n]

theorem rough_one (e : 16*T ≤ N) (j₀ : T ≤ 2^t) (i : d ≤ T) (x : X)
    {Z : ℝ} (m : |Z| ≤ K*vol X) (u : ℝ) :
    let φ := Tent.weight G T x
    let Q := ceiling B j R r t K low
    D.testCost f φ + (Z + D.flow f φ - clamp Q u)^2 ≤
      longPrice B j R r t K low * D.testCost f φ + restoreFee (vol X) K Q := by
  intro φ Q
  let g := D.test f φ
  have p := a.fixed line
  have j₁ := a.trace_bound v top p (mask D.unmarked g)
  rw [D.masked_trace v.active,← v.trace_mask] at j₁
  have d₁ := (a.span_pos line).trans_le i
  have q := (a.tent_bound v top p b x e j₀ d₁).trans
    (ceiling_tent B j R r t v.bound low)
  have n := D.testCost_nonneg f φ
  rw [mul_comm] at j₁
  apply (rough_scalar j₁ n q m u).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (abs_nonneg _))) n) le_rfl


omit a v b top line in
theorem rejected {Q Z M : ℝ} (n : 0 ≤ Q) (m : |Z| ≤ K*M) (u : ℝ) :
    (Z-clamp Q u)^2 ≤ restoreFee M K Q := by
  have c := pow_le_pow_left₀ (abs_nonneg _) (clamp_bound n u) 2
  have d := pow_le_pow_left₀ (abs_nonneg _) m 2
  rw [sq_abs] at c d
  unfold restoreFee
  linarith only [c,d,sq_nonneg (Z + clamp Q u),sq_nonneg (K*M),sq_nonneg Q]

def restored (N B j R r t τ : ℕ) (K low : ℝ) :=
  longPrice B j R r t K low * thinPrice B j R r t τ K low +
    8*ceiling B j R r t K low * |midPrice N B j R r t τ K low 90|

omit a v b top line in
theorem restore_nn (N B j R r t τ : ℕ) (n : 0 ≤ K) (low : ℝ) :
    0 ≤ restored N B j R r t τ K low := by
  have := ceiling_nonneg B j R r t n low
  unfold restored longPrice thinPrice magnitude
  positivity

include endp in
theorem restore_main (e : 16*T ≤ N) (i : d ≤ T) (p : d^2 ≤ N)
    (c : 2^k ≤ d) (y : D.Axial G N f) :
    longPrice B j R r t K low * (∑ x, D.testCost f (Tent.weight G T x)) +
      8*ceiling B j R r t K low * (∑ x, |midTrace D h N k f (Tent.weight G T x)|) ≤
    restored N B j R r t τ K low / 2^k * bulkSize D G f d τ := by
  have n := ceiling_nonneg B j R r t v.bound low
  have l₁ := a.thin_gain v b top endp line e i p
  have := a.span_pos line
  have l₂ := a.middle_sum v b top endp line e ((a.span_pos line).trans_le i) (k := k)
    (by omega) y
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity : (0:ℝ) < 2^k)]
  have z := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (show (2:ℝ)^k ≤ d by exact_mod_cast c)
      (sum_nonneg (s := univ) fun x _ => D.testCost_nonneg f (Tent.weight G T x))).trans l₁)
    (show 0 ≤ longPrice B j R r t K low by unfold longPrice; positivity)
  have f₁ := (show 0 ≤ vol X by unfold vol; positivity).trans (bulk_volume D G f d τ)
  have z₂ := mul_le_mul_of_nonneg_left
    (l₂.trans (mul_le_mul_of_nonneg_right (le_abs_self _) f₁))
    (show 0 ≤ 8*ceiling B j R r t K low by positivity)
  unfold restored
  linarith only [z,z₂]

end Layout
end Probe
end Gap

end PD3
