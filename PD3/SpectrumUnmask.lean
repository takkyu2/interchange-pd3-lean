module

public import PD3.LegAverage
public import PD3.SpectrumMarked
public import PD3.SelectEnergy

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
  {l : List I} {h : I → Bool} {f : I → ℝ}
  {q : ℝ} {s δ : ℝ}
open Probe Probe.Layout

variable (C : Chart 3 N G) (D : Probe I X) {n : ℕ} {tail : List I}
open Real

theorem count_max (k : ℕ) {M a : ℝ} (m : 0 ≤ M) (a₀ : 0 ≤ a) (P : Prop) :
    ind P * a^k ≤ ind P * (2*M)^k + Leg.factor k * exp (-M) * exp (1*a) := by
  have u : 0 ≤ Leg.factor k := by unfold Leg.factor; positivity
  rcases le_total a (2*M) with b|b
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a₀ b _) (ind_mem P).1) (by positivity)
  refine le_add_of_nonneg_of_le (mul_nonneg (ind_mem P).1
    (pow_nonneg (mul_nonneg (by norm_num) m) _))
    ((mul_le_of_le_one_left (pow_nonneg a₀ _) (ind_mem P).2).trans ?_)
  rw [mul_assoc,← exp_add]
  exact (Leg.power_le a₀ k).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith)) u)

theorem firing_tail (k₀ : ℕ) (A : (I → Bool) → Prop) (hq : 0 ≤ q) (hp : 0 < low) (k : q ≤ low)
    {M V : ℝ} (m : 0 ≤ M) (e : 2*((Fintype.card I:ℝ)*(q/low)) ≤ M - V) :
    (Flags.marks I q low).E (fun h => ind (A h) * (Flags.count univ h:ℝ)^k₀) ≤
      (Flags.marks I q low).prob A * (2*M)^k₀ + Leg.factor k₀ * exp (-V) := by
  let μ := Flags.marks I q low
  have a := div_nonneg hq hp.le
  have b := (div_le_one hp).mpr k
  have d : μ.E (fun h => exp (1*(Flags.count univ h:ℝ))) ≤ exp (M-V) := by
    apply (Flags.mgf_le a b univ 1).trans
    rw [card_univ,exp_le_exp]
    have y : exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
    linarith only [e,mul_le_mul_of_nonneg_left y (mul_nonneg (Nat.cast_nonneg (Fintype.card I)) a)]
  refine (μ.mono (fun h => count_max k₀ m (Nat.cast_nonneg (Flags.count univ h)) (A h))).trans ?_
  rw [Law.add,Law.mul_const,Law.const_mul]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left d (by unfold Leg.factor; positivity)).trans_eq (by
    rw [mul_assoc,← exp_add,show -M + (M-V) = -V by ring])

def discard (e : ℕ) (V s δ low : ℝ) :=
  12^(e+1) * ((8*V * exp (-(δ/low)/2) + V * exp (-(32*s/low)/2)) *
    (2*((32*s/low)*V + V))^(2*(e+1)) + Leg.factor (2*(e+1))*exp (-V))

omit [DecidableEq X] in
theorem discard_estimate (S : Schedule I X) (e : ℕ) {m : List I}
    (L W : List (List I)) (a : ∀ i ∈ L, G.Sweep S.edge i)
    (o : S.order = L.flatten) (b : ∀ i ∈ W, G.Sweep S.edge i)
    (ord : S.order = W.flatten ++ m) (u : L.length*q ≤ s) (v : δ ≤ W.length*q)
    (hq : 0 ≤ q) (p₀ : 0 < low) (z : q ≤ low) :
    12^(e+1) * (Flags.marks I q low).E (fun h =>
      ind (¬Flags.Complete S G W.flatten (32*s/low) h) * (Flags.count univ h:ℝ)^(2*(e+1))) ≤
        discard e (vol X) s δ low := by
  let M := (32*s/low)*vol X + vol X
  have h : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg _) hq).trans u
  have hn : W.flatten.Nodup := (List.nodup_append.mp (ord ▸ S.nodup :
    (W.flatten ++ m).Nodup)).1
  have f : 2*((Fintype.card I:ℝ)*(q/low)) ≤ M-vol X := by
    unfold M
    rw [add_sub_cancel_right]
    exact Wind.flag_mean S L a o hq p₀ u (Fine.edges_card G)
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 12^(e+1))
  refine (firing_tail (2*(e+1)) _ hq p₀ z (by unfold M vol; positivity) f).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((Flags.regular S hq p₀ z L W a o b hn u v).trans
      (add_le_add (mul_le_mul_of_nonneg_right (Fine.edges_card G) (exp_pos _).le) le_rfl))
    (pow_nonneg (by unfold M vol; positivity) _)) le_rfl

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
open Real

def moment (D : Probe I X) (f : I → ℝ) (e : ℕ) :=
  (joint D.p).E fun w => D.power f w^(e+1)

theorem moment_pos (f : I → ℝ) (e : ℕ) : 0 ≤ moment D f e :=
  (joint D.p).nonneg_E fun w => pow_nonneg (power_pos D w f) _

theorem split_flags (h : I → Bool) (b : ∀ i, |f i| ≤ 1) (G : Ground X) (m : 0 ≤ M)
    (d τ e : ℕ) (K low : ℝ) (l : List I) :
    (joint (Flags.rates low h)).E (fun w => D.power f w^(e+1)) ≤
      ind (Flags.Complete D.C G l K h) * (joint (Flags.rates low h)).E
        (fun w => total D.C₀.wiring D.P (coeff M d τ) (tests D G f τ) w ^ (e+1)) +
      12^(e+1) * (ind (¬Flags.Complete D.C G l K h) * (Flags.count univ h:ℝ)^(2*(e+1))) := by
  by_cases ok : Flags.Complete D.C G l K h
  · rw [ind_true ok,one_mul,ind_false (not_not.mpr ok),zero_mul,mul_zero,add_zero]
    exact (joint _).mono fun w => pow_le_pow_left₀ (power_pos D w f)
      (power_le_total D w G f m d τ) _
  rw [ind_false ok,zero_mul,zero_add,ind_true ok,one_mul,pow_mul,← mul_pow]
  refine le_trans ?_ (le_of_eq ((joint (Flags.rates low h)).const _))
  refine (joint _).mono_on fun w p => pow_le_pow_left₀ (power_pos D w f) ?_ _
  exact (Wind.power_count D b w).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Nat.cast_nonneg _) (Nat.cast_le.mpr (Wind.count_under_flag p)) _) (by norm_num))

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
variable (b : ∀ i, |f i| ≤ 1) (m : 0 ≤ M) (d e : ℕ)
  (L W : List (List I)) (c : ∀ i ∈ L, G.Sweep D.C.edge i)
  (o : D.C.order = L.flatten) (y : ∀ i ∈ W, G.Sweep D.C.edge i)
  (order : D.C.order = W.flatten ++ tail)
  (u : L.length*q ≤ s) (v : δ ≤ W.length*q)
  (hq : 0 ≤ q) (p₀ : 0 < low) (p₁ : low ≤ 1/2) (z : q ≤ low)
  (rates : ∀ i, (D.p i).mass true = q)
include b m c o u hq p₀ p₁ z rates

include C in
theorem main_price (a : q ≤ 1/128) (endp : Tent.RangeEnd N τ) (K : ℝ) (l : List I) :
    markedDiag D G f d τ e q K low M l ≤ legRate s M τ e * vol X := by
  have k := Flags.combine hq z p₀ (by linarith : low ≤ 1) D.p rates
  refine le_trans ?_ (diag_average D b C m d endp e D.p rates hq a L c o u)
  rw [← k]
  exact (Flags.marks I q low).mono fun h => mul_le_of_le_one_left
    ((joint (Flags.rates low h)).nonneg_E fun w =>
      diagonal_pos _ _ _ _ (coeff_pos m d τ) _) (ind_mem _).2

include y order v

theorem unmask (τ : ℕ) :
    moment D f e ≤ marked D G f d τ e q (32*s/low) low M W.flatten +
      discard e (vol X) s δ low := by
  unfold moment
  have k := Flags.combine hq z p₀ (by linarith : low ≤ 1) D.p rates
  rw [← k]
  refine ((Flags.marks I q low).mono fun h =>
    split_flags D h b G m d τ e (32*s/low) low W.flatten).trans ?_
  rw [Law.add,Law.const_mul]
  exact add_le_add le_rfl (discard_estimate D.C e L W c o y order u v hq p₀ z)

theorem unmask_mean (τ : ℕ) (ν : Law (Finset X)) :
    ν.E (fun Z => moment (addPins D Z) f e) ≤
      ν.E (fun Z => marked (addPins D Z) G f d τ e q (32*s/low) low M W.flatten) +
      discard e (vol X) s δ low := by
  refine (ν.mono (fun Z => unmask (addPins D Z) b m d e L W c o y order
    u v hq p₀ p₁ z rates τ)).trans_eq ?_
  rw [Law.add,Law.const]

end Spectrum
end Gap

end PD3
