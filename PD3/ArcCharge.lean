module

public import PD3.SimpleMoment
public import PD3.Variation
public import PD3.MaxArc

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Dyadic
open Real Pin TraceArc Gap.Wind
variable {s : ℝ} {n t j i : ℕ} {x : Loc} {ω : Ω}

def scales (n : ℕ) := Nat.log 2 (volumeN n+1)

theorem leg_fits (h : i < scales n) : 2^i ≤ volumeN n := by
  have e := Nat.pow_log_le_self 2 (Nat.succ_ne_zero (volumeN n))
  have a : 2^i < 2^scales n := Nat.pow_lt_pow_right (by decide) h
  change 2 ^ scales n ≤ volumeN n + 1 at e
  omega

theorem scales_small : Polylog (fun n => (scales n:ℝ)) := by
  have c := (mod_volume.add (mod_const 1)).log_small
    (Eventually.of_forall fun n => le_add_of_nonneg_left (V_pos n).le)
  refine (c.mul (slow_const (1/log 2))).mono (Eventually.of_forall fun n => ?_)
  rw [abs_of_nonneg (Nat.cast_nonneg _),← mul_div_assoc,mul_one,
    le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)),← log_pow]
  exact log_le_log (by positivity) (by
    unfold V scales
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero (volumeN n)))

def chargeAt (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) (x : Loc) :=
  siteTerm s n (2^i-1) (2^i) x ω / (2:ℝ)^i

def price (s : ℝ) (n : ℕ) (ω : Ω) (x : Loc) :=
  4*scales n * ∑ i ∈ range (scales n), chargeAt s n ω i x

theorem charge_nn (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) (x : Loc) :
    0 ≤ chargeAt s n ω i x := by
  unfold chargeAt siteTerm timeSq
  split <;> positivity

theorem price_nn (s : ℝ) (n : ℕ) (ω : Ω) (x : Loc) :
    0 ≤ price s n ω x :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => charge_nn ..)

theorem leg_diff (s : ℝ) (n : ℕ) (ω : Ω) (x : Loc) (a i : ℕ)
    (e : a+2^i ≤ t) (b : Long (box s n ω) x (t-1)) :
    ((S s n ω x (a+2^i) 0:ℝ) - (S s n ω x a 0:ℝ))^2 =
      (2:ℝ)^i * chargeAt s n ω i ((box s n ω)^[a] x) := by
  have z : Long (box s n ω) x (2^i-1) := fun j h => b j (by omega)
  rw [leg_sum,Pi.add_apply,Int.cast_add,add_sub_cancel_left,chargeAt,
    mul_div_cancel₀ _ (by positivity),siteTerm,long_shift (box_inj s n ω),ite_eq_left z]
  rfl

theorem simple_price (hx : x ∈ sites 3 n) (ht : t ≤ life s n x ω) :
    (S s n ω x t 0:ℝ)^2 ≤ ∑ a ∈ range t, price s n ω ((box s n ω)^[a] x) := by
  have h : Long (box s n ω) x (t-1) := by
    rw [duration s n ω hx]
    have z : 0 < life s n x ω := card_pos.mpr ⟨x,self_mem _ hx⟩
    omega
  have t₀ : t ≤ volumeN n :=
    ht.trans ((card_le_card (filter_subset ..)).trans_eq (size_eq n))
  have d := segment (f := fun a => (S s n ω x a 0:ℝ))
    (w := fun i a => chargeAt s n ω i ((box s n ω)^[a] x))
    (scales n) (Nat.log_mono_right (Nat.succ_le_succ t₀)) (fun _ _ => charge_nn ..)
    (fun i a e => (leg_diff s n ω x a i e h).le)
  have u : (S s n ω x 0 0:ℝ) = 0 := by simp [S]
  unfold price
  rw [← mul_sum]
  rwa [u,sub_zero] at d

end Dyadic

end PD3
