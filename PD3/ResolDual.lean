module

public import PD3.ResolCycle
public import PD3.CurrentBudget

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

variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  {t k : ℕ} {β M : ℝ} {x y : I × X}

variable {d τ T : ℕ} {f : I → ℝ}
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)

def bulkSize (D : Probe I X) (G : Ground X) (f : I → ℝ) (d τ : ℕ) :=
  vol X + Tent.modes G (D.current f) τ + (∑ x, D.current f x)^2/d

theorem bulk_volume (D : Probe I X) (G : Ground X) (f : I → ℝ) (d τ : ℕ) :
    vol X ≤ bulkSize D G f d τ :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (Tent.modes_nonneg ..)) (by positivity)

def driftPrice (B j R r t τ : ℕ) (K low : ℝ) :=
  magnitude (2*K + 6*(K^2 * batchPrice B j R r K low 1 (spatialLoss B j R r K low) + K*(4/low)))
    (6 * Tent.dualLoss τ t * spatialLoss B j R r K low)
    (18 * anchorLoss B j R r t K low)

include a v b top endp line

theorem forced_action (U : I × X → ℝ) (i : D.Idle h U) (w : ∀ z ∈ D.cut, U z = 0) :
    (∑ z, D.forcedRow f z * U z)^2 ≤
      3 * marginal B j R r t τ K low 1 (spatialLoss B j R r K low)
        (anchorLoss B j R r t K low / d) G (D.current f) * D.bareWork U := by
  let Z := fun (_ : Unit) (_ : X) => (1:ℝ)
  let V := fun _ : Unit => U
  have m : batchGrid D s V Z = D.potentialAt U ∘ s := by
    funext x
    simp [batchGrid,Z,V]
  have j₀ : batchWork D V = D.bareWork U := by simp [batchWork,V]
  have y := a.batch_action v zero_le_one (Z := Z) (U := V) (by simp [Z])
    (fun _ => w) (fun _ => i) b top endp
    (E := spatialLoss B j R r K low)
    (L := anchorLoss B j R r t K low / d)
    (by rw [m,j₀]; exact a.grid U v i)
    (by rw [m,j₀]; exact a.pinned_mean v U top i w line D.x)
  simpa only [j₀,Z,V,Fintype.sum_unique,D.source_eq,mul_one] using y

theorem drift_action (U : I × X → ℝ) (i : D.Idle h U) (w : ∀ z ∈ D.cut, U z = 0) :
    (∑ z, drift D.bare D.p (GateCharge.spatial D.C₀ f) z * U z)^2 ≤
      driftPrice B j R r t τ K low * bulkSize D G f d τ * D.bareWork U := by
  rw [D.drift_decomp f U w]
  have z := a.forced_action v b top endp line U i w
  have y := v.free_action f U b.1 w
  unfold driftPrice bulkSize
  apply le_trans _ (mul_le_mul_of_nonneg_right (triple_bound
    (by unfold vol; positivity : 0 ≤ vol X) (Tent.modes_nonneg ..) (by positivity) _ _ _)
    (D.bare_nonneg U))
  unfold marginal at z
  have g (x y : ℝ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by linarith only [sq_nonneg (x-y)]
  apply (g _ _).trans
  simp only [div_eq_mul_inv] at *
  linarith only [z,y]

def midPrice (N B j R r t τ : ℕ) (K low M : ℝ) :=
  (2*Real.log N) * (|K + slopeCost N (greenCost B j R r t K low) K M| +
    2*driftPrice B j R r t τ K low)

def midTrace (D : Probe I X) (h : I → Bool) (N k : ℕ) (f : I → ℝ) (φ : X → ℝ) :=
  traceWith D.bare D.p (D.test f φ) (D.res h (rate N)) -
  traceWith D.bare D.p (D.test f φ) (D.res h (rate (2^k)))

theorem middle (c : 2^k < N) {η : X → X → ℝ} (n : 0 ≤ M) (e : tame G M η)
    {φ : X → ℝ} (F : X → X → ℝ)
    (g : ∀ i z, f i * (φ (D.C.edge i).x - η (D.C.edge i).x z) =
      F z (D.C.edge i).y - F z (D.C.edge i).x) :
    (2:ℝ)^k * |midTrace D h N k f φ| ≤
      midPrice N B j R r t τ K low M * bulkSize D G f d τ := by
  have V := bulk_volume D G f d τ
  have W : 0 ≤ vol X := by unfold vol; positivity
  have Y : 0 ≤ driftPrice B j R r t τ K low := by unfold driftPrice magnitude; positivity
  have i : 0 < N := (Nat.zero_le _).trans_lt c
  have z₀ : 0 < rate N := by unfold rate; positivity
  have j₀ : rate N < rate (2^k) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact pow_lt_pow_left₀ (by exact_mod_cast c) (by positivity) (by decide)
  obtain ⟨α,⟨l₁,l₂⟩,z⟩ := trace_mean (D.bare_grounded v.active) z₀
    (D.events h) (D.test f φ) j₀
  have j₁ : α*((2:ℝ)^k)^2 ≤ 1 := by
    unfold rate at l₂
    push_cast at l₂
    exact (le_div_iff₀ (by positivity)).mp l₂.le
  have h₀ := a.res_slope v top (a.fixed line) l₁.le n e b.1 j₁ F g
    (mul_nonneg Y (W.trans V)) (a.drift_action v b top endp line)
  have l₀ := sub_nonneg.mpr (Real.log_le_log z₀ j₀.le)
  have l₃ : Real.log (rate (2^k)) - Real.log (rate N) ≤ 2*Real.log N := by
    have m : rate (2^k) ≤ 1 := by
      unfold rate
      exact (one_div_le_one_div_of_le zero_lt_one
        (one_le_pow₀ (by exact_mod_cast (show (1:ℕ) ≤ 2^k from one_le_pow₀ (by decide))))).trans_eq (by norm_num)
    have o := Real.log_nonpos (rate_nonneg _) m
    rw [show Real.log (rate N) = -(2*Real.log N) by
      rw [rate,one_div,Real.log_inv,Real.log_pow]; norm_num]
    linarith
  unfold midTrace res
  rw [z,abs_mul,abs_of_nonneg l₀,mul_left_comm,midPrice,mul_assoc]
  refine mul_le_mul l₃ (h₀.trans ?_) (by positivity) (l₀.trans l₃)
  rw [add_mul _ (2 * driftPrice ..),mul_assoc 2]
  exact add_le_add (mul_le_mul (le_abs_self _) V W (abs_nonneg _)) le_rfl

end Layout
end Probe
end Gap

end PD3
