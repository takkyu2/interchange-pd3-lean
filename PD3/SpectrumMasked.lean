module

public import PD3.SpectrumDemand
public import PD3.PowerRestriction

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {D : Probe I X} {l : List I} {h : I → Bool} {f : I → ℝ}
  {q : ℝ} {s δ : ℝ}
open Probe Probe.Layout

variable (C : Chart 3 N G) (D : Probe I X) (n d τ e : ℕ)

def primary (n d τ e : ℕ) (V K M A : ℝ) :=
  (normal n d τ e K M A*V)^(e+1)

def damage (n d τ e : ℕ) (V K M A : ℝ) :=
  (normal n d τ e K M A*V + penalty n τ e V K M*2)^(e+1)

variable {V A : ℝ}

theorem primary_pos (K : ℝ) (v : 0 ≤ V) (m : 0 ≤ M) (p : 0 ≤ A) :
    0 ≤ primary n d τ e V K M A :=
  pow_nonneg (mul_nonneg (normal_pos n d τ e K m p) v) _

theorem damage_pos (K : ℝ) (v : 0 ≤ V) (m : 0 ≤ M) (p : 0 ≤ A) :
    0 ≤ damage n d τ e V K M A :=
  pow_nonneg (add_nonneg (mul_nonneg (normal_pos n d τ e K m p) v)
    (mul_nonneg (penalty_pos n τ e K m v) (by norm_num))) _

theorem balance_power (K : ℝ) (v : 0 ≤ V) (m : 0 ≤ M) (p : 0 ≤ A) (P Q : Prop) :
    balance n d τ e V K M A P Q ^ (e+1) ≤
      primary n d τ e V K M A + damage n d τ e V K M A * (ind P + ind Q) := by
  by_cases h : P ∨ Q
  · have a := ind_or P Q
    rw [ind_true h] at a
    refine le_add_of_nonneg_of_le (primary_pos n d τ e K v m p)
      (le_trans ?_ (le_mul_of_one_le_right (damage_pos n d τ e K v m p) a))
    refine pow_le_pow_left₀ (balance_pos n d τ e K m p v P Q)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (penalty_pos n τ e K m v))) _
    linarith only [(ind_mem P).2,(ind_mem Q).2]
  simp only [balance,primary,ind_false (not_or.mp h).1,ind_false (not_or.mp h).2,add_zero,
    mul_zero,le_refl]

def hazard (D : Probe I X) (C : Chart 3 N G) (B J R r e : ℕ) (q : ℝ) (l : List I)
    (p : I → Law Bool) (K low : ℝ) :=
  (1+K*vol X/low) * (joint p).prob (fun w => ¬D.openCloud C B J R r q l w) +
  (joint p).prob (fun w => unstable (D.wired w) C B J R r e q l)

theorem hazard_pos (B J R r : ℕ) (q : ℝ) (l : List I) (p : I → Law Bool)
    (v : 0 ≤ K) (m : 0 < low) :
    0 ≤ hazard D C B J R r e q l p K low :=
  add_nonneg (mul_nonneg (by unfold vol; positivity) (Law.prob_mem ..).1)
    (Law.prob_mem ..).1

theorem combine_hazard (B J R r : ℕ) (l : List I)
    (hq : 0 ≤ q) (z : q ≤ low) (p₀ : 0 < low) (p₁ : low ≤ 1/2)
    (rates : ∀ i, (D.p i).mass true = q) :
    (Flags.marks I q low).E
      (fun h => hazard D C B J R r e q l (Flags.rates low h) K low) =
      hazard D C B J R r e q l D.p K low := by
  have u := Flags.combine hq z p₀ (by linarith : low ≤ 1) D.p rates
  unfold hazard Law.prob
  rw [Law.add,Law.const_mul,u,u]

end Spectrum
end Gap

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {l : List I} {h : I → Bool} {f : I → ℝ}
  {q : ℝ} {s δ : ℝ}
open Probe Probe.Layout

variable (C : Chart 3 N G) (D : Probe I X) {n : ℕ} {tail : List I}
variable (a : proper N B J j R r q) (b : D.Sectioned G N f)
  (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (ord : D.C.order = l ++ tail) (ed : ∀ i, D.C.edge i ∈ G.edges)
  (kp : 0 ≤ K) (p₀ : 0 < low) (p₁ : low ≤ 1/2)
  (m : Fits M N d) (space : 4 * lengthNeeded e d < N) (r₀ : r ≤ d)
  (line : Gap.diagonal C (lengthNeeded e d) ⊆ insert D.x D.A)
  (x : weight n τ e (price N B j R r t τ e K low) ≤ M)

include a b top endp ord ed kp p₀ p₁ m space r₀ line x

theorem masked (h : I → Bool) :
    ind (Flags.Complete D.C G l K h) *
      (joint (Flags.rates low h)).E (fun w =>
        demand D.C₀.wiring D.P (coeff M d τ) (tests D G f τ) w (Flags.rates low h)
          (D.openCloud C B J R r q l) e n ^ (e+1)) ≤
    primary n d τ e (vol X) K M (price N B j R r t τ e K low) +
      damage n d τ e (vol X) K M (price N B j R r t τ e K low) *
        hazard D C B J R r e q l (Flags.rates low h) K low := by
  let p := Flags.rates low h
  let A := price N B j R r t τ e K low
  have v : 0 ≤ vol X := by unfold vol; positivity
  have ap : 0 ≤ A := price_pos ..
  have y := damage_pos n d τ e K v m.positive.le ap
  by_cases ok : Flags.Complete D.C G l K h
  case neg =>
    rw [ind_false ok,zero_mul]
    exact add_nonneg (primary_pos n d τ e K v m.positive.le ap)
      (mul_nonneg y (hazard_pos C D e B J R r q l p kp p₀))
  rw [ind_true ok,one_mul]
  let E (w : I → Bool) : Probe I X := {D with p := p,w := w}
  have win (w : I → Bool) (a : 0 < (joint p).mass w) : (E w).Window G l h K low :=
    ⟨a,rfl,p₀,p₁,kp,ok,⟨tail,ord⟩,ed⟩
  have step (w) (u : 0 < (joint p).mass w) :=
    (pow_le_pow_left₀ (demand_pos ..)
      (demand_bound C (win w u) a b top endp m space r₀ line x) (e+1)).trans
      (balance_power n d τ e K v m.positive.le ap _ _)
  refine ((joint p).mono_on step).trans ?_
  rw [Law.add,Law.const,Law.const_mul,Law.add]
  obtain ⟨w,pw⟩ := positive_setting p
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add ((win w pw).setting_risk (D.openCloud C B J R r q l)) le_rfl) y)

theorem masked_average (z : q ≤ low) (rates : ∀ i, (D.p i).mass true = q) :
    (Flags.marks I q low).E (fun h =>
      ind (Flags.Complete D.C G l K h) *
      (joint (Flags.rates low h)).E (fun w =>
        demand D.C₀.wiring D.P (coeff M d τ) (tests D G f τ) w (Flags.rates low h)
          (D.openCloud C B J R r q l) e n ^ (e+1))) ≤
    primary n d τ e (vol X) K M (price N B j R r t τ e K low) +
      damage n d τ e (vol X) K M (price N B j R r t τ e K low) *
        hazard D C B J R r e q l D.p K low := by
  refine ((Flags.marks I q low).mono
    (masked C D a b top endp ord ed kp p₀ p₁ m space r₀ line x)).trans_eq ?_
  rw [Law.add,Law.const,Law.const_mul,combine_hazard C D e B J R r l a.2.2.2.2.2.2 z p₀ p₁ rates]

end Spectrum
end Gap

end PD3
