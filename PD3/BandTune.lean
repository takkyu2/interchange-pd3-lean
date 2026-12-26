module

public import PD3.BandCut
public import PD3.BandShort
public import PD3.TuneSpan

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Probe Current.Resol Real
variable {a x y z v ε γ K : ℝ} {i j h : ℤ} {A H O r : ℕ}

variable {ρ L q : ℝ} {U : ℕ}
variable (g : 1000 ≤ a) (e : (A:ℝ) = a)
include g e

theorem clock_tight (l : 2*q ≤ a) (p : 0 < q) :
    tight (Probe.rate A) (exp (-q)) (A^3) ∧ Probe.rate A < exp q := by
  have u : 1 ≤ a := le_trans (by norm_num) g
  have j := zero_lt_one.trans_le u
  let R := Probe.rate A
  have pos : 0 < R := by unfold R Probe.rate; rw [e]; positivity
  have small : R ≤ 1 := by
    unfold R Probe.rate
    rw [e]
    exact div_le_one_of_le₀ (one_le_pow₀ u) (by positivity)
  have s : 0 < 1+R := by positivity
  have h := log_le_sub_one_of_pos (inv_pos.mpr s)
  rw [log_inv] at h
  have r : R / 2 ≤ log (1+R) := by
    have m : R/2 ≤ R/(1+R) :=
      div_le_div_of_nonneg_left pos.le s (by linarith)
    rw [show R/(1+R) = 1-(1+R)⁻¹ by field_simp; ring] at m
    linarith
  have y : q ≤ ((A^3:ℕ):ℝ) * log (1+R) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _))
    push_cast
    unfold R Probe.rate
    rw [e,show a^3 * (1/a^2/2) = a/2 by field_simp]
    linarith only [l]
  refine ⟨⟨(exp_pos _).le,?_⟩,small.trans_lt (one_lt_exp_iff.mpr p)⟩
  change 1 ≤ (1+R)^(A^3)*_
  rw [← exp_log s,← exp_nat_mul,← exp_add,one_le_exp_iff]
  linarith only [y]

theorem space_limits {N : ℕ} (t : a^400 ≤ T) (z : 16*T ≤ N)
    (c : (r:ℝ) ≤ a) :
    A^2 ≤ N ∧ 2*r+1 ≤ A^3 ∧ A ≤ T ∧ r ≤ A^80 ∧ 4*A^80 < N := by
  have j : 1 ≤ a := le_trans (by norm_num) g
  have u : 1000 ≤ A := by rw [← e] at g; exact_mod_cast g
  have p : r ≤ A := by rw [← e] at c; exact_mod_cast c
  have m : A^400 ≤ T := by rw [← e] at t; exact_mod_cast t
  have l (i : ℕ) (h : i ≤ 400) := (pow_le_pow_right₀ (show 1 ≤ A by omega) h).trans m
  have k := l 80 (by decide)
  have f := le_self_pow₀ (show 1 ≤ A by omega) (show 80 ≠ 0 by decide)
  have b := pow_le_pow_right₀ (show 1 ≤ A by omega) (show 2 ≤ (3:ℕ) by decide)
  have w : 2*r+1 ≤ A^2 := by nlinarith
  exact ⟨(l 2 (by decide)).trans (by omega),w.trans b,f.trans k,p.trans f,by omega⟩


omit g e

open Canopy Wind
variable {B k J : ℕ} {δ u : ℝ}

def base (k : ℕ) : ℕ := 2^k

def plan (B m : ℕ) (s δ : ℝ) (n k : ℕ) : Scales where
  B := B
  m := m
  i := testLevel n
  t := fineLevel n
  τ := lastLevel n
  u := spanLength B m s n
  k := k
  H := (base k)^3
  jumps := base k
  M := limitCut ((base k)^80)
  s := s
  δ := δ
  low := thinning n
  γ := exp (tests n)
  ε := exp (-tests n)

theorem plan_ready
    (tune : tuned B m (testLevel n) (side n) J (spanLength B m s n)
      (fineLevel n) (lastLevel n) s (thinning n))
    (b : (base k:ℝ) = a) (g : 1000 ≤ a)
    (t : a^400 ≤ T) (z : 16*T ≤ side n)
    (l : 2*tests n ≤ a) (c : (spanLength B m s n:ℝ) ≤ a) :
    (plan B m s δ n k).ready (side n) J ∧
    (plan B m s δ n k).withinRange (side n) T := by
  obtain ⟨h,j,r₀,_,p,c₀,t₀,f₀,u₀⟩ := tune
  have r := (Nat.cast_le.mpr r₀).trans c
  obtain ⟨v,w,x,_,_⟩ := space_limits g b t z r
  obtain ⟨cp,ch⟩ := clock_tight g b l (tests_pos n)
  have m₀ : spanLength B m s n ≤ base k := by rw [← b] at c; exact_mod_cast c
  have v₁ := t₀.2
  exact ⟨⟨h,j,p,c₀,t₀,f₀,⟨r₀,u₀⟩,m₀,v,cp,w,ch⟩,z,by
    change T ≤ 2^fineLevel n
    omega,x⟩


end CurrentBand
end Gap

end PD3
