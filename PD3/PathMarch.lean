module

public import PD3.PathMask

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks Marks Gap Gap.Wind VectorOrder
variable {s η K : ℝ} {n r k m j : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {y : I → Point 3 n}

open Equiv
variable {i : I} {u v : unitInterval} {b : I → R3}

open TraceArc PD3.Dyadic
variable {G M H : ℕ}

def march (ρ : Perm I) (b : I → R3) (i : I) (u : unitInterval) : R3 :=
  fun d => ∑ l ∈ prefixSet ρ i u, b l d

theorem march_eq (s : ℝ) (ω : Ω) (h : Injective y) (i : I)
    (u : unitInterval) (d : Fin 3) :
    let π := physical s n ω
    let ρ := Marks.order π y
    march ρ (xVector s n ω y) i u d =
      leg s n ω (y i) (elapsed π y i (tick u (ringAt ρ i).card)) d := by
  intro π ρ
  rw [march,prefixSet,strip,sum_image (strip_inj (fits ρ i u)),leg_paid]
  exact receipt_walk π h i _ (axisTrue s n ω d)

def swing (s : ℝ) (n H : ℕ) (ω : Ω) := 2 * ∑ d, bound s n H ω d

theorem swing_nn (s : ℝ) (n H : ℕ) (ω : Ω) : 0 ≤ swing s n H ω :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => bound_nn ..)

theorem march_close (h : volumeN n ≤ G*M) (p : 0 < M) (hH : 0 < H)
    (e : timing I n M (clocks s n k M G ω y) ≤ H/V n) (d : Injective y)
    (a : i ∈ bucket s n ω y j) (b : j < k) (u : unitInterval) (l : Fin 3) :
    |pathAt s n ω j (y i).val u l -
      march (Marks.order (physical s n ω) y) (xVector s n ω y) i u l| ≤ swing s n H ω := by
  let π := physical s n ω
  let ρ := Marks.order π y
  let C := (ringAt ρ i).card
  have z : classAt s n ω (y i) = cycleAt s n ω j := (mem_filter.mp a).2
  have t : elapsed π y i (tick u C) ≤ (classAt s n ω (y i)).card :=
    (elapsed_mono π y i (tick_le u C)).trans_eq ((elapsed_lap π d i).trans (size_physical ..))
  have w : tick u (lengthAt s n ω j) ≤ (classAt s n ω (y i)).card := by
    rw [z]; exact tick_le u _
  have q := leg_distance ((tick_dist h p d a b u).trans e) t w l
  rw [abs_sub_comm] at q
  have f : bound s n H ω l ≤ ∑ d, bound s n H ω d :=
    single_le_sum (f := bound s n H ω) (fun _ _ => bound_nn ..) (mem_univ l)
  rw [march_eq s ω d,swing,two_mul]
  refine (abs_sub_le _ (leg s n ω (y i) (tick u (lengthAt s n ω j)) l) _).trans ?_
  exact add_le_add ((leg_interp z hH u l).trans f) (q.trans f)


theorem bound_sq (hs : 0 < s) (n H : ℕ) (d : Fin 3) :
    Integrable (fun ω => bound s n H ω d ^ 2) (law 3 s) ∧
    (∫ ω, bound s n H ω d ^ 2 ∂law 3 s) = ∫ ω, shortCrest s n H ω ∂law 3 s := by
  have j : Integrable (shortCrest s n H) (law 3 s) := by
    simpa using short_int_pow hs n H 0
  have h := Axis.short_square hs n H d
  simp only [bound,div_pow,Real.sq_sqrt (V_pos n).le]
  exact ⟨h.integrable_iff.mp j,h.integral_eq.symm⟩

theorem bound_int (hs : 0 < s) (n H : ℕ) (d : Fin 3) :
    Integrable (fun ω => bound s n H ω d) (law 3 s) := by
  have m : Measurable (fun ω => bound s n H ω d) := (short_meas s n H d).div_const _
  refine ((integrable_const (1:ℝ)).add (bound_sq hs n H d).1).mono'
    m.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (bound_nn ..)]
  change bound s n H ω d ≤ 1 + bound s n H ω d ^ 2
  nlinarith only [sq_nonneg (bound s n H ω d-1)]

theorem bound_avg (hs : 0 < s) (n H : ℕ) (d : Fin 3) :
    (∫ ω, bound s n H ω d ∂law 3 s)^2 ≤ ∫ ω, shortCrest s n H ω ∂law 3 s := by
  have y := TailEstimate.integrated (integrable_const (1:ℝ)) (bound_sq hs n H d).1
    (bound_int hs n H d) (fun _ => zero_le_one) (fun _ => sq_nonneg _)
    (fun _ => (one_mul _).symm.le)
  simpa only [integral_const,probReal_univ,one_smul,one_mul,(bound_sq hs n H d).2] using y

theorem swing_int (hs : 0 < s) (n H : ℕ) : Integrable (swing s n H) (law 3 s) :=
  (integrable_finsetSum _ fun d _ => bound_int hs n H d).const_mul 2

theorem swing_limit {H : ℕ → ℕ} (hs : 0 < s)
    (h : Tendsto (fun n => ∫ ω, shortCrest s n (H n) ω ∂law 3 s) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, swing s n (H n) ω ∂law 3 s) atTop (𝓝 0) := by
  have v := h.sqrt
  rw [Real.sqrt_zero] at v
  have a (d : Fin 3) : Tendsto (fun n => ∫ ω, bound s n (H n) ω d ∂law 3 s)
      atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun _ => bound_nn ..)
      (fun n => Real.le_sqrt_of_sq_le (bound_avg hs n (H n) d)) v
  unfold swing
  simp_rw [integral_const_mul,fun n => integral_finsetSum univ
    (fun d _ => bound_int hs n (H n) d)]
  simpa only [sum_const_zero,mul_zero] using (tendsto_finsetSum univ (fun d _ => a d)).const_mul 2


end ArcRoot

end PD3
