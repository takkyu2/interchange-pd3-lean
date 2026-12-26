module

public import PD3.PoolSetup

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Pool

open Toth34.Route Toth34.Grid Conduct Canopy Wind Slots MeshLift Current
set_option synthInstance.maxSize 512
variable {n m R : ℕ} {s ρ a b : ℝ} {l : List (Indices 3 n s m)} {o : draw n s m}

variable {A : Setup} {i : Fin 3}

theorem guard_cut (y : Ready A l) (i : Fin 3) (o : draw n s m)
    (f : Point 3 n → ℝ) (ha : 0 < a) :
    (∑ x, max 0 (|f x * distance A l i (o,x)| - 1/a^7)) ≤
      a * (provision A l i o + ∑ x, f x^8) := by
  by_cases v : usable A l o
  · have th := sample_thin y v
    have t := (chosen y v).2
    have m := reserve_pay y v i
    obtain ⟨g,a,m₀,b,n₀,z,c,hs,hp,hf,hq,l',ord⟩ := y
    have h := radius_total (world n) (sample A o) g.base t th (electric A i o)
      (adjusted_idle _ th _) (by positivity : 0 ≤ 32*s/A.p) ord ha f
    simp only [distance,ite_eq_left v]
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add m le_rfl) ha.le)
  have p := provision_nn y i o
  have w : (0:ℝ) - 1/a^7 ≤ 0 := sub_nonpos.mpr (by positivity)
  simp only [distance,ite_eq_right v,mul_zero,abs_zero,max_eq_left w,sum_const_zero]
  positivity

theorem anchor_clip (y : Ready A l) (i d : Fin 3) (ρ : ℝ) (ha : 0 < a)
    (h : (lot n s ρ A.p m).E (provision A l i) ≤ V n * b) :
    norm₁ (rooted (lot n s ρ A.p m))
      (slope moveRoot (anchor A l i) d -
        Harmonic.clip (1/a^7) ∘ slope moveRoot (anchor A l i) d) ≤ a * (b+1) := by
  let μ := lot n s ρ A.p m
  rw [clip_loss _ (by positivity),rooted,Law.pair_E]

  have v := V_pos n
  refine le_trans (b := μ.E (fun o => a * (provision A l i o + V n) * (V n)⁻¹))
    (μ.mono fun o => ?_) ?_
  · rw [uniform_E,vol_eq,← div_eq_mul_inv]
    have t := guard_cut y i o (fun _ => 1) ha
    simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one,card_univ] at t
    rw [← show (vol (Point 3 n) : ℝ) = (Fintype.card (Point 3 n) : ℝ) from rfl, vol_eq] at t
    refine div_le_div_of_nonneg_right ((sum_le_sum fun x _ => ?_).trans t) v.le
    exact max_le_max le_rfl (sub_le_sub ((step_guard y i d (o,x)).trans (le_abs_self _)) le_rfl)
  rw [Law.mul_const,Law.const_mul,Law.add,Law.const,← div_eq_mul_inv,div_le_iff₀ v]
  unfold μ
  linarith only [mul_le_mul_of_nonneg_left h ha.le]

def loadRate (A : Setup) (s : ℝ) :=
  capacityCost A.B * (capacityCost A.B *
    (2 * ((tariff A.B^(1+A.r))^8 * allowance (tariff A.B^8))) +
    2 * capacityCost A.B * clockCost s A.p 4)

def credit (A : Setup) (s b : ℝ) :=
  meterCost A.B (32*s/A.p) A.p * (4 * b) + loadRate A s

def taxes (A : Setup) (ρ : ℝ) (l : List (Indices 3 n s m)) := ∀ D : ℝ, 0 ≤ D →
    (lot n s ρ A.p m).E (fun o =>
      totalTax (world n) A.B (testLevel n) (A.B^A.r) (fog A.r A.B A.p l o) D) ≤ V n * allowance D

theorem provision_mean (y : Ready A l) (h : chance s m ≤ A.p) (z : bounded n s m A.p)
    (t : taxes A ρ l) (w : (lot n s ρ A.p m).E (payoff A.B A.r A.k A.p (ceilingW n) l i)
      ≤ V n * b) :
    (lot n s ρ A.p m).E (provision A l i) ≤ V n * credit A s b := by
  obtain ⟨g,a,m₀,b,n₀,z₀,c,hs,hp,hf,hq,l',ord⟩ := y
  have f := moment_sum (ρ*V n) hq hp h z 4
  rw [vol_eq] at f
  have u : 0 ≤ capacityCost A.B := by unfold capacityCost; positivity
  have v := meterCost_nn A.B (by positivity : 0 ≤ 32*s/A.p) hp
  unfold provision loadSum
  simp only [Law.add,Law.const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w
    (by norm_num : (0:ℝ) ≤ 4)) v) (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (t (tariff A.B^8) (by positivity))
        (by positivity : 0 ≤ (tariff A.B^(1+A.r))^8)) (by norm_num : (0:ℝ) ≤ 2)) u)
      (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 2*capacityCost A.B))) u)).trans_eq ?_
  unfold credit loadRate
  ring

end Gap.Pool

end PD3
