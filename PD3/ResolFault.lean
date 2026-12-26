module

public import PD3.ResolReversal
public import PD3.ThinnedBudget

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

def fault (V Q : ℝ) (l : List I) (K : ℝ) (G : Ground X) (h : I → Bool) :=
  ind (¬Flags.Complete D.C G l K h) * (V * (8 * (Flags.count univ h:ℝ)^2 + Q^2))

theorem fault_band (b : ∀ i, |f i| ≤ 1) (d : 0 < T) (q : 0 ≤ Q)
    (e : 0 < (joint (Flags.rates low h)).mass w) (G : Ground X) (u : X → ℝ) :
    D.bandMode G f T w - D.shiftBand G T f Q u w ≤
      vol X * (8 * (Flags.count univ h:ℝ)^2 + Q^2) := by
  let a := (Flags.count univ h:ℝ)
  have y : (Flags.count univ w:ℝ) ≤ a := Nat.cast_le.mpr (Wind.count_under_flag e)
  have t (x : X) :
      |(D.wired w).signed f (Tent.weight G T x)| ≤ 2*a := by
    let φ := Tent.weight G T x
    have n : ∀ i, |D.weightedField f φ i| ≤ 1 := by
      intro i
      rw [weightedField,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (b _)).trans (tent_unit G d x _)
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _).trans
    exact (Wind.firing_mass D.C n w).trans (mul_le_mul_of_nonneg_left y (by norm_num))
  simp only [bandMode,Tent.band,current_eq,shiftBand,← sum_sub_distrib]
  refine (sum_le_card_nsmul _ _ (8*a^2+Q^2) (fun x _ => ?_)).trans_eq ?_
  · have c := pow_le_pow_left₀ (abs_nonneg _) (clamp_bound q (u x)) 2
    have v := pow_le_pow_left₀ (abs_nonneg _) (t x) 2
    rw [sq_abs] at c v
    linarith only [c,v,sq_nonneg ((D.wired w).signed f (Tent.weight G T x) + clamp Q (u x))]
  rw [nsmul_eq_mul,card_univ,vol]


variable (C : Chart 3 N G) (a : proper N B J j R r q)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)
  (y : D.Axial G N f) (e : 16*T ≤ N) (j₀ : T ≤ 2^t) (i : d ≤ T) (p : d^2 ≤ N)
  (c : 2^k ≤ d) (order : D.C.order = l ++ m) (edge : ∀ i, D.C.edge i ∈ G.edges)
  (n : 0 ≤ K) (p₀ : 0 < low) (p₁ : low ≤ 1/2)
include a b top endp line y e j₀ i p c order edge n p₀ p₁

theorem conditional_mode (u : X → ℝ) (h : I → Bool) :
    let good := D.openCloud C B J R r q l
    let μ := joint (Flags.rates low h)
    let Q := Layout.ceiling B j R r t K low
    μ.E (D.bandMode G f T) - μ.E (D.shiftBand G T f Q u) ≤
      restored N B j R r t τ K low / 2^k *
        (vol X + μ.E (D.totalModes G f τ) + μ.E (D.largeMode f)/d) +
      6 * μ.E (fun w => D.briefError G l K low r k T f u (h,w)) +
      vol X * restoreFee (vol X) K Q * ((1+2*K*vol X/low) * μ.prob (fun w => ¬good w)) +
      D.fault (vol X) Q l K G h := by
  intro good μ Q
  by_cases z : Flags.Complete D.C G l K h
  · obtain ⟨w,hw⟩ := positive_setting (Flags.rates low h)
    let Z := D.observed low (h,w)
    have v : Z.Window G l h K low := ⟨hw,rfl,p₀,p₁,n,z,⟨m,order⟩,edge⟩
    rw [fault,ind_false (not_not.mpr z),zero_mul,add_zero,sub_le_iff_le_add]
    exact v.brief_average C a b top endp line y e j₀ i p c u
  rw [fault,ind_true z,one_mul,← Law.sub]
  have p₂ := restore_nn N B j R r t τ n low
  have p₃ := μ.nonneg_E (D.totalModes_nonneg G f τ)
  have p₄ := μ.nonneg_E (D.largeMode_nonneg f)
  have p₅ : 0 ≤ μ.E (fun w => D.briefError G l K low r k T f u (h,w)) :=
    μ.nonneg_E fun w => sum_nonneg fun _ _ => sq_nonneg _
  have p₆ := (μ.prob_mem (fun w => ¬good w)).1
  have d₀ : 0 < T := (show 0 < 2^k by positivity).trans_le (c.trans i)
  apply le_add_of_nonneg_of_le (by unfold restoreFee vol; positivity)
  exact (μ.mono_on (fun w s => D.fault_band b.1 d₀ (ceiling_nonneg B j R r t n low)
    s G u)).trans_eq (μ.const _)



theorem mixed_mode (z : q ≤ low) (rates : ∀ i, (D.p i).mass true = q) (u : X → ℝ) :
    let good := D.openCloud C B J R r q l
    let μ := joint D.p
    let Q := Layout.ceiling B j R r t K low
    μ.E (D.bandMode G f T) - μ.E (D.shiftBand G T f Q u) ≤
      restored N B j R r t τ K low / 2^k *
        (vol X + μ.E (D.totalModes G f τ) + μ.E (D.largeMode f)/d) +
      6 * (ensemble I q low).E (D.briefError G l K low r k T f u) +
      vol X * restoreFee (vol X) K Q * ((1+2*K*vol X/low) * μ.prob (fun w => ¬good w)) +
      (Flags.marks I q low).E (D.fault (vol X) Q l K G) := by
  intro good μ Q
  have q₀ : 0 ≤ q := a.2.2.2.2.2.2
  have g := Flags.combine q₀ z p₀ (by linarith : low ≤ 1) D.p rates
  have t₀ := (Flags.marks I q low).mono
    (D.conditional_mode C a b top endp line y e j₀ i p c order edge n p₀ p₁ u)
  simp only [Law.sub,Law.add,Law.const_mul,div_eq_mul_inv,Law.mul_const,Law.const,Law.prob,g] at t₀
  rw [ensemble_E]
  simp only [div_eq_mul_inv,Law.prob]
  exact t₀


end Probe
end Gap

end PD3
