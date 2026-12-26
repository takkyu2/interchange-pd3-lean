module

public import Specification
public import PD3.PDMoment

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open scoped BoundedContinuousFunction

theorem theta_unit (s : ℝ) : theta 3 s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

def testPower {k : ℕ} (i : Fin k) (m : ℕ) : (Fin k → ℝ) →ᵇ ℝ :=
  let F : C((Fin k → ℝ), ℝ) := ⟨fun v => (min (max 0 (v i)) 1)^m, by fun_prop⟩
  have h (x) : F x ∈ Set.Icc (0:ℝ) 1 :=
    bounded_pow ⟨le_min (le_max_left ..) zero_le_one, min_le_right ..⟩ _
  BoundedContinuousFunction.mkOfBound F 1 fun x y => by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(h x).1,(h y).2], by linarith [(h x).2,(h y).1]⟩

theorem testPower_eq {k : ℕ} (i : Fin k) (m : ℕ) (v : Fin k → ℝ)
    (h : v i ∈ Set.Icc (0:ℝ) 1) : testPower i m v = v i ^ m := by
  change (min (max 0 (v i)) 1)^m = _
  rw [max_eq_right h.1,min_eq_left h.2]

theorem Ranked.power {s : ℝ} (h : Ranked s) (i m : ℕ) :
    Tendsto (fun n => ∫ ω, share s n ω i ^ m ∂law 3 s) atTop
      (𝓝 (theta 3 s ^ m * (∫ u, pd u i ^ m ∂sticks))) := by
  let j : Fin (i+1) := ⟨i,Nat.lt_succ_self i⟩
  have a (n : ℕ) (ω : Ω) :
      testPower j m (fun k => share s n ω k.val) = share s n ω i ^ m :=
    testPower_eq _ _ _ ⟨share_nonneg ..,share_le_one ..⟩
  have b (u : Sticks) :
      testPower j m (fun k => theta 3 s * pd u k.val) = theta 3 s ^ m * pd u i ^ m := by
    rw [testPower_eq _ _ _ (bounded_mul (theta_unit s) ⟨pd_nonneg .., pd_unit ..⟩),mul_pow]
  have r := h (i+1) (testPower j m)
  simp_rw [a,b,integral_const_mul] at r
  exact r

theorem Ranked.mass {s : ℝ} (h : Ranked s) (hs : 0 < s) : MassLimit s := by
  have a := ((pd_means (by decide : 0 < 1)).mul_left (theta 3 s)).tendsto_sum_nat
  simp only [Nat.cast_one,div_one,mul_one,pow_one] at a
  refine Nm_of_prefix hs _ a fun k => tendsto_finsetSum _ fun i _ => ?_
  simpa only [pow_one] using h.power i 1

theorem Ranked.pair {s : ℝ} (h : Ranked s) : PairLimit s := by
  have a := ((pd_means (by decide : 0 < 2)).mul_left (theta 3 s ^ 2)).tendsto_sum_nat
  rw [Nat.cast_ofNat,← mul_div_assoc,mul_one] at a
  exact pair_of_prefix _ a fun k => tendsto_finsetSum _ fun i _ => h.power i 2

theorem Joint.rankedEnds {s K : ℝ} (h : Joint s K) : RankedEnds s K := by
  intro k φ
  let f : C(Observation k, Fin k → ℝ × R3) :=
    ⟨fun x i => ((x i).1, (x i).2 1), by fun_prop⟩
  have a := h k (φ.compContinuous f)
  simp_rw [← endpoints_law s _ k φ]
  exact a

theorem RankedEnds.ranked (hw : IsProbabilityMeasure wiener) {s K : ℝ} (h : RankedEnds s K) :
    Ranked s := by
  intro k φ
  let f : C((Fin k → ℝ × R3), Fin k → ℝ) := ⟨fun x i => (x i).1, by fun_prop⟩
  have a := h k (φ.compContinuous f)
  have e : (∫ z, φ (fun i => theta 3 s * pd z.1 i.val) ∂target) =
      ∫ u, φ (fun i => theta 3 s * pd u i.val) ∂sticks := by
    unfold target
    rw [integral_fun_fst (fun u => φ (fun i => theta 3 s * pd u i.val)),probReal_univ,one_smul]
  rw [← e]
  exact a

end PD3
