module

public import PD3.ResolCoarse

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
variable (C : Chart 3 N G) (a : proper N B J j R r q)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d) {u₀ : ℕ}
  (fit : fitsCoarse N B j R r t τ u₀ K low) (ud : u₀ ≤ d)
  (y : D.Axial G N f) (e : 16*T ≤ N) (j₀ : T ≤ 2^t) (i : d ≤ T) (p : d^2 ≤ N)
  (c : 2^k ≤ d) (order : D.C.order = l ++ m) (edge : ∀ i, D.C.edge i ∈ G.edges)
  (n : 0 ≤ K) (p₀ : 0 < low) (p₁ : low ≤ 1/2)
include a b top endp line fit ud y e j₀ i p c order edge n p₀ p₁

theorem conditional_bulk (u : X → ℝ) (h : I → Bool) :
    let good := D.openCloud C B J R r q l
    let μ := joint (Flags.rates low h)
    let Q := Layout.ceiling B j R r t K low
    μ.E (D.bandMode G f T) - μ.E (D.shiftBand G T f Q u) ≤
      bulkPrice N B j R r t τ u₀ K low * vol X / 2^k +
      6 * μ.E (fun w => D.briefError G l K low r k T f u (h,w)) +
      bulkRisk (vol X) N B j R r t τ K low * μ.prob (fun w => ¬good w) +
      D.fault (vol X) Q l K G h := by
  intro good μ Q
  have v₀ : 0 ≤ vol X := Nat.cast_nonneg _
  by_cases z : Flags.Complete D.C G l K h
  · obtain ⟨w,hw⟩ := positive_setting (Flags.rates low h)
    let Z := D.observed low (h,w)
    have v : Z.Window G l h K low := ⟨hw,rfl,p₀,p₁,n,z,⟨m,order⟩,edge⟩
    have g := D.conditional_mode C a b top endp line y e j₀ i p c order edge n p₀ p₁ u h
    have ctrl := Window.control (D := Z) C a b top endp line fit ud v
    dsimp only at g ctrl
    rw [← mul_assoc (vol X * _)] at g
    unfold bulkPrice bulkRisk
    rw [mul_assoc (restored ..)]
    exact bulk_combine k (restore_nn N B j R r t τ n low)
      (volume_nn _ N B j R r t τ u₀ n p₀ v₀).2 (μ.prob_mem (fun w => ¬good w)).1 g ctrl
  rw [fault,ind_true z,one_mul,← Law.sub]
  obtain ⟨r₁,r₂⟩ := bulk_nn _ N B j R r t τ u₀ n p₀ v₀
  have p₅ : 0 ≤ μ.E (fun w => D.briefError G l K low r k T f u (h,w)) :=
    μ.nonneg_E fun w => sum_nonneg fun _ _ => sq_nonneg _
  have p₆ := (μ.prob_mem (fun w => ¬good w)).1
  have d₀ : 0 < T := (show 0 < 2^k by positivity).trans_le (c.trans i)
  apply le_add_of_nonneg_of_le (by positivity)
  exact (μ.mono_on (fun w s => D.fault_band b.1 d₀ (ceiling_nonneg B j R r t n low)
    s G u)).trans_eq (μ.const _)

theorem mixed_bulk (z : q ≤ low) (rates : ∀ i, (D.p i).mass true = q) (u : X → ℝ) :
    let good := D.openCloud C B J R r q l
    let μ := joint D.p
    let Q := Layout.ceiling B j R r t K low
    μ.E (D.bandMode G f T) - μ.E (D.shiftBand G T f Q u) ≤
      bulkPrice N B j R r t τ u₀ K low * vol X / 2^k +
      6 * (ensemble I q low).E (D.briefError G l K low r k T f u) +
      bulkRisk (vol X) N B j R r t τ K low * μ.prob (fun w => ¬good w) +
      (Flags.marks I q low).E (D.fault (vol X) Q l K G) := by
  intro good μ Q
  have q₀ : 0 ≤ q := a.2.2.2.2.2.2
  have g := Flags.combine q₀ z p₀ (by linarith : low ≤ 1) D.p rates
  have t₀ := (Flags.marks I q low).mono
    (D.conditional_bulk C a b top endp line fit ud y e j₀ i p c order edge n p₀ p₁ u)
  simp only [Law.sub,Law.add,Law.const_mul,div_eq_mul_inv,Law.const,Law.prob,g] at t₀
  rw [ensemble_E]
  simp only [div_eq_mul_inv,Law.prob]
  exact t₀



variable {ε γ : ℝ} {O : ℕ}
    (t₀ : tight (rate (2^k)) ε H) (w₁ : 2*r+1 ≤ H) (w₂ : 2*H+2 ≤ O)
    (t₁ : rate (2^k) < γ)

include t₀ w₁ w₂ t₁

theorem restored_bulk (z : q ≤ low) (rates : ∀ i, (D.p i).mass true = q) :
    let good := D.openCloud C B J R r q l
    let μ := joint D.p
    let Q := Layout.ceiling B j R r t K low
    μ.E (D.bandMode G f T) ≤
      bulkPrice N B j R r t τ u₀ K low * vol X / 2^k +
      6 * D.totalBrief G l K low q r k T H O γ ε +
      bulkRisk (vol X) N B j R r t τ K low * μ.prob (fun w => ¬good w) +
      (Flags.marks I q low).E (D.fault (vol X) Q l K G) +
      2*Q*D.imbalance G T f := by
  intro good μ Q
  let u := D.anchorMean G l K low q r k T f
  have w := D.mixed_bulk C a b top endp line fit ud y e j₀ i p c order edge n p₀ p₁ z rates u
  have d₀ : 0 < T := (show 0 < 2^k by positivity).trans_le (c.trans i)
  have k₀ := D.anchor_error t₀ w₁ w₂ t₁ C l q low n b.1 y d₀ (by omega)
  apply (sub_le_iff_le_add.mp w).trans
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left k₀ (by norm_num))) le_rfl) le_rfl)
    (D.imbalance_bound G T f (ceiling_nonneg B j R r t n low) u)




end Probe
end Gap

end PD3
