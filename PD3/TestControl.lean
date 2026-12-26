module

public import PD3.GridDistance
public import PD3.SampleDebit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind Pulse
variable {s η L b Q : ℝ} {n r m k j M : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {y : I → Point 3 n} {C : Finset Loc}
  {f : ℝ → ℝ} {w : ℕ → ℕ → ℝ}

def weighted (s : ℝ) (n : ℕ) (f : ℝ → ℝ) (ω : Ω) :=
  ∑ C ∈ loops s n ω, f (C.card / Nm s n) * energy s n ω C

def byCard (w : ℕ → ℕ → ℝ) (S : Finset I) := w S.card

theorem weighted_int (hs : 0 < s) (n : ℕ) (f : ℝ → ℝ) :
    Integrable (weighted s n f) (law 3 s) := by
  let B := ∑ i ∈ range (volumeN n + 1), |f (i / Nm s n)|
  have a : Measurable (weighted s n f) := measurable_obs s n fun cs _ g =>
    ∑ C ∈ cs, f (C.card / Nm s n) * ((((∑ z ∈ C, g z) 0:ℤ):ℝ)^2 / V n)
  refine ((Phi_integrable hs n).const_mul B).mono' a.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,Phi,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun C h => ?_)
  rw [abs_mul,abs_of_nonneg (energy_nonneg ..)]
  have c := card_bound h
  unfold V at c
  have d : C.card ≤ volumeN n := by exact_mod_cast c
  exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun i : ℕ => |f (i/Nm s n)|)
    (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le d))) (energy_nonneg ..)

variable (I) in
theorem snap_stamp (s : ℝ) (n r : ℕ) (ω : Ω) (w : ℕ → ℕ → ℝ) :
    snapAt s n r (byCard (I := I) w) ω =
      ∑ C ∈ loops s n ω, (batch I (Point 3 n)).E (stamp s n r ω w C) * energy s n ω C := by
  simp only [snapAt,snapped,stamp,byCard,← Law.mul_const,← Law.sum]
  exact Law.congr _ fun x => sum_congr rfl fun C _ => by split <;> simp

variable (I) in
theorem stamp_paid [Nonempty I] (h : C ∈ loops s n ω) (v : 0 < η)
    (o : η ≤ Nm s n / V n) (l : 0 ≤ L) (q : 0 < Q)
    (u : r ≤ M) (z : V n / Q < M + 1)
    (b' : 0 ≤ b) (t : GridUpper f w η L b) :
    f ((C.card:ℝ)/Nm s n) ≤ (batch I (Point 3 n)).E (stamp s n r ω w C) + b +
      ind (C.card ≤ M) + chargeRate Q L η * (budget I s n r ω + noise (Fintype.card I)) := by
  have x := (batch I (Point 3 n)).mono (fun y =>
    stamp_control (y := y) h v o l q u z b' t)
  rw [Law.const,Law.add,Law.add,Law.add,Law.const,Law.const,Law.const_mul,Law.add,Law.const] at x
  refine x.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (slip_mean h) le_rfl) ?_))
  unfold chargeRate
  positivity

variable (I) in
theorem weighted_bound [Nonempty I] (v : 0 < η) (o : η ≤ Nm s n / V n)
    (l : 0 ≤ L) (q : 0 < Q) (u : r ≤ M) (z : V n / Q < M + 1)
    (b' : 0 ≤ b) (t : GridUpper f w η L b) :
    weighted s n f ω ≤ snapAt s n r (byCard (I := I) w) ω + b * Phi s n ω +
      shortEnergy s n M ω + chargeRate Q L η * debit I s n r ω := by
  have e : debit I s n r ω = (budget I s n r ω + noise (Fintype.card I)) * Phi s n ω := by
    unfold debit budget sampleLoss
    ring
  rw [e,← mul_assoc (chargeRate Q L η),snap_stamp,Phi,shortEnergy,sum_filter,mul_sum,
    mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun C h => ?_
  have m := mul_le_mul_of_nonneg_right (stamp_paid I h v o l q u z b' t) (energy_nonneg s n ω C)
  simpa only [add_mul,ind,ite_mul,one_mul,zero_mul] using m

variable (I) in
theorem weighted_mean [Nonempty I] (hs : 0 < s)
    (v : 0 < η) (o : η ≤ Nm s n / V n)
    (l : 0 ≤ L) (q : 0 < Q) (u : r ≤ M) (z : V n / Q < M + 1)
    (b' : 0 ≤ b) (t : GridUpper f w η L b) :
    (∫ ω, weighted s n f ω ∂law 3 s) ≤ (∫ ω, snapAt s n r (byCard (I := I) w) ω ∂law 3 s)
      + b * (∫ ω, Phi s n ω ∂law 3 s) + (∫ ω, shortEnergy s n M ω ∂law 3 s) +
      chargeRate Q L η * ∫ ω, debit I s n r ω ∂law 3 s := by
  have a := snap_int hs (W := byCard (I := I) w) (fun S => t.2.1 S.card) n r
  have d := (Phi_integrable hs n).const_mul b
  have e := short_int hs n M
  have j := (debit_int I hs n r).const_mul (chargeRate Q L η)
  have A : Integrable (fun ω => snapAt s n r (byCard (I := I) w) ω +
      b * Phi s n ω) (law 3 s) := a.add d
  have B : Integrable (fun ω => snapAt s n r (byCard (I := I) w) ω +
      b * Phi s n ω + shortEnergy s n M ω) (law 3 s) := A.add e
  rw [← integral_const_mul,← integral_const_mul,← integral_add a d,← integral_add A e,
    ← integral_add B j]
  exact integral_mono (weighted_int hs n f) (B.add j)
    (fun _ => weighted_bound I v o l q u z b' t)

end Marks

end PD3
