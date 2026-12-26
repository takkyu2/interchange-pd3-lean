module

public import PD3.PinInactive

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Current MeshLift
namespace Pin
open Marks Gap Gap.Wind VectorOrder ProbabilityTheory
set_option synthInstance.maxSize 512
variable {s K p H : ℝ} {n m r j : ℕ} {d e : Fin 3} {P : Finset (Point 3 n)} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {x : I → Point 3 n} {R : ℕ → ℕ}
open Splice Two Blocks Detect Pulse TraceArc MarkedCurrent PD3.Dyadic

def diagonalVec := unitVec 0 + unitVec 1

omit [Fintype I] [DecidableEq I] in
theorem skew_gauge (K : ℝ) (S : Finset I) (ρ : Equiv.Perm I) (x : I → ℝ) (b : I → R3) :
    gauge K diagonalVec diagonalVec S ρ x b =
      clipErr (2*K) (Z S (fun i => b i 0 + b i 1)) := by
  have a : scalar diagonalVec diagonalVec = 2 := by
    rw [diagonalVec,scalar_plus,unit_at,unit_at]
    norm_num [unitVec,Blocks.direction]
  rw [Blocks.gauge,clipErr,a,mul_comm K]
  simp only [productAt,diagonalVec,scalar_plus,unit_at,Z,pow_two]

def both (s : ℝ) (n : ℕ) (ω : Ω) (x : I → Point 3 n) (d : Fin 3) :=
  fun i => xVector s n ω x i d

theorem skew_sample_price (s K : ℝ) (n r : ℕ) (ω : Ω) (x : I → Point 3 n) :
    |clipErr (2*K) (skew s n (pins x) 0 1 ω) -
      gauge K diagonalVec diagonalVec (liveSet s n ω r x) (Marks.order (physical s n ω) x)
        (xLength s n ω x) (xVector s n ω x)| ≤
    ind (defect (physical s n ω) x r) +
      (2*dropped (liveSet s n ω r x) (both s n ω x 0) +
       2*dropped (liveSet s n ω r x) (both s n ω x 1)) := by
  rw [skew_gauge]
  by_cases h : defect (physical s n ω) x r
  · rw [ind_true h]
    refine le_trans ?_ (le_add_of_nonneg_right (add_nonneg
      (mul_nonneg zero_le_two (dropped_nn ..)) (mul_nonneg zero_le_two (dropped_nn ..))))
    have a (t u : ℝ) : |clipErr (2*K) t-clipErr (2*K) u| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(clip_range (2*K) t).1,(clip_range (2*K) t).2,
        (clip_range (2*K) u).1,(clip_range (2*K) u).2]
    exact a _ _
  rw [ind_false h,zero_add,← skew_all (stable_roster h).1.1]
  let y := both s n ω x 0 + both s n ω x 1
  refine (clip_lip ..).trans ?_
  change |Z univ y - Z (liveSet s n ω r x) y| ≤ _
  rw [← dropped_eq,abs_of_nonneg (dropped_nn ..)]
  exact dropped_mix ..

def skewRead (I : Type) [Fintype I] [DecidableEq I] (s K : ℝ) (n : ℕ) (ω : Ω) :=
  (batch I (Point 3 n)).E fun x => clipErr (2*K) (skew s n (pins x) 0 1 ω)

variable (I) in
theorem skew_read_price (s K : ℝ) (n r : ℕ) (ω : Ω) :
    |skewRead I s K n ω -
      xRead s n r (gauge (I := I) K diagonalVec diagonalVec) ω| ≤
    failure I s n r ω + (2*xComponent s n r 0 (dropped (I := I)) ω +
                         2*xComponent s n r 1 (dropped (I := I)) ω) := by
  have a := abs_mean (batch I (Point 3 n)) (skew_sample_price s K n r ω)
  simp only [Law.sub,Law.add,Law.const_mul] at a
  exact a

theorem skewRead_int (s K : ℝ) (n m : ℕ) :
    Integrable (skewRead (Fin m) s K n) (law 3 s) ∧
    skewBatch s n m 0 1 (2*K) = ∫ ω, skewRead (Fin m) s K n ω ∂law 3 s := by
  let μ := batch (Fin m) (Point 3 n)
  have a (x : Fin m → Point 3 n) (_ : x ∈ univ) :=
    (skewClip_int s (pins x) 0 1 (2*K)).const_mul (μ.mass x)
  refine ⟨integrable_finsetSum _ a,?_⟩
  simp only [skewBatch,skewProbe,skewRead,Law.E]
  rw [integral_finsetSum _ a]
  simp only [integral_const_mul,μ]


theorem skew_batch_price (hs : 0 < s) (K : ℝ) (n m r : ℕ) :
    |skewBatch s n m 0 1 (2*K) -
      avg s n r (Blocks.gauge (I := Fin m) K diagonalVec diagonalVec)| ≤
    (∫ ω, failure (Fin m) s n r ω ∂law 3 s) +
      4 * (m:ℝ) * ∫ ω, debitPin (Fin m) s n r ω ∂law 3 s := by
  obtain ⟨a,b⟩ := skewRead_int s K n m
  obtain ⟨c,p⟩ := dropped_integral (Fin m) hs 0 n r
  obtain ⟨d,q⟩ := dropped_integral (Fin m) hs 1 n r
  have t := failure_int (Fin m) s n r
  have l : Integrable (fun ω => 2*xComponent s n r 0 (dropped (I := Fin m)) ω +
      2*xComponent s n r 1 (dropped (I := Fin m)) ω) (law 3 s) :=
    (c.const_mul 2).add (d.const_mul 2)
  rw [b,VectorOrder.avg,← integral_sub a (xRead_int (gauge_small K diagonalVec diagonalVec) s n r)]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (t.add l)
    (Eventually.of_forall (skew_read_price (Fin m) s K n r))).trans ?_)
  simp only [Fintype.card_fin] at p q
  simp only [Pi.add_apply]
  rw [integral_add t l,integral_add (c.const_mul 2) (d.const_mul 2),integral_const_mul,integral_const_mul]
  linarith only [p,q]


end Pin

end PD3
