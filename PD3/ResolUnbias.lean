module

public import PD3.ResolFault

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

variable {C : Chart 3 N G} {q : ℝ} {s : X → X} {f : I → ℝ}
  {T t τ d k : ℕ} {good : (I → Bool) → Prop}

open Layout
variable {w : I → Bool}

variable {Q : ℝ} {u : X → ℝ} {P : I → Law Bool}

variable {ε γ : ℝ} {O : ℕ}
    (t₀ : tight (rate (2^k)) ε H) (w₁ : 2*r+1 ≤ H) (w₂ : 2*H+2 ≤ O)
    (t₁ : rate (2^k) < γ)

def anchorMean (G : Ground X) (l : List I) (K low q : ℝ) (r k T : ℕ) (f : I → ℝ) (x : X) :=
  (ensemble I q low).E (D.brief G l K low r (rate (2^k)) f (Tent.weight G T x))

def imbalance (G : Ground X) (T : ℕ) (f : I → ℝ) :=
  ∑ x, |(joint D.p).E (fun w => (D.wired w).signed f (Tent.weight G T x))|

theorem imbalance_bound (G : Ground X) (T : ℕ) (f : I → ℝ) (n : 0 ≤ Q) (u : X → ℝ) :
    (joint D.p).E (D.shiftBand G T f Q u) ≤ 2*Q*D.imbalance G T f := by
  unfold shiftBand imbalance
  rw [Law.sum,mul_sum]
  refine sum_le_sum (fun x _ => ?_)
  rw [Law.const_mul]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (clamp_bound n _) (by norm_num))
    (abs_nonneg _)

def totalBrief (G : Ground X) (l : List I) (K low q : ℝ)
    (r k T H O : ℕ) (γ ε : ℝ) :=
  ∑ x, briefPrice (vol X) K (rate (2^k)) γ ε T r H O (D.leakMass G l K low q H O x T)

include t₀ w₁ w₂ t₁

theorem anchor_error (C : Chart 3 N G) (l : List I) (q low : ℝ)
    (n : 0 ≤ K) (b : ∀ i, |f i| ≤ 1) (y : D.Axial G N f) (d : 0 < T) (e : T ≤ N) :
    (ensemble I q low).E (D.briefError G l K low r k T f (D.anchorMean G l K low q r k T f)) ≤
      D.totalBrief G l K low q r k T H O γ ε := by
  have j : 0 < rate (2^k) := by unfold rate; positivity
  unfold briefError totalBrief
  rw [Law.sum]
  exact sum_le_sum fun x _ => D.brief_variance C n d b w₁ w₂ y e j t₀ t₁ l q low x


variable (C : Chart 3 N G) (a : proper N B J j R r q)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)
  (y : D.Axial G N f) (e : 16*T ≤ N) (j₀ : T ≤ 2^t) (i : d ≤ T) (p : d^2 ≤ N)
  (c : 2^k ≤ d) (order : D.C.order = l ++ m) (edge : ∀ i, D.C.edge i ∈ G.edges)
  (n : 0 ≤ K) (p₀ : 0 < low) (p₁ : low ≤ 1/2)
include a b top endp line y e j₀ i p c order edge n p₀ p₁

theorem restored_mode (z : q ≤ low) (rates : ∀ i, (D.p i).mass true = q) :
    let good := D.openCloud C B J R r q l
    let μ := joint D.p
    let Q := Layout.ceiling B j R r t K low
    μ.E (D.bandMode G f T) ≤
      restored N B j R r t τ K low / 2^k *
        (vol X + μ.E (D.totalModes G f τ) + μ.E (D.largeMode f)/d) +
      6 * D.totalBrief G l K low q r k T H O γ ε +
      vol X * restoreFee (vol X) K Q * ((1+2*K*vol X/low) * μ.prob (fun w => ¬good w)) +
      (Flags.marks I q low).E (D.fault (vol X) Q l K G) +
      2*Q*D.imbalance G T f := by
  intro good μ Q
  let u := D.anchorMean G l K low q r k T f
  have w := D.mixed_mode C a b top endp line y e j₀ i p c order edge n p₀ p₁ z rates u
  have d₀ : 0 < T := (show 0 < 2^k by positivity).trans_le (c.trans i)
  have k₀ := D.anchor_error t₀ w₁ w₂ t₁ C l q low n b.1 y d₀ (by omega)
  apply (sub_le_iff_le_add.mp w).trans
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left k₀ (by norm_num))) le_rfl) le_rfl)
    (D.imbalance_bound G T f (ceiling_nonneg B j R r t n low) u)


end Probe
end Gap

end PD3
