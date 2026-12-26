module

public import PD3.BatchDense

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Gap Gap.Wind Pulse Pin TraceArc MarkedCurrent PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s C A H B : ℝ} {n r m k M : ℕ} {R : ℕ → ℕ} {u : ℕ → ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {ω : Ω}
  {W : Finset I → ℕ → ℝ}

def highEntry (y : I → ℝ) :=
  (univ : Finset (Option I)).sup' univ_nonempty (fun a => a.elim (0:ℝ) fun i => y i ^ 2)

omit [DecidableEq I] in
theorem highEntry_nn (y : I → ℝ) : 0 ≤ highEntry y :=
  le_sup' (fun a : Option I => a.elim (0:ℝ) fun i => y i ^ 2) (mem_univ none)

omit [DecidableEq I] in
theorem entry_le (y : I → ℝ) (i : I) : y i ^ 2 ≤ highEntry y :=
  le_sup' (fun a : Option I => a.elim (0:ℝ) fun i => y i ^ 2) (mem_univ (some i))

omit [DecidableEq I] in
theorem highEntry_le {y : I → ℝ} (p : 0 ≤ A) (h : ∀ i, y i ^ 2 ≤ A) : highEntry y ≤ A :=
  sup'_le _ _ fun a _ => by cases a with
    | none => exact p
    | some i => exact h i

def highAt (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) :=
  incoming s n r (I := I) (fun _ y => highEntry y)

def highMean (s : ℝ) (n r m : ℕ) :=
  ∫ ω, highAt (Fin m) s n r ω ∂law 3 s

variable (I) in
theorem high_range (s : ℝ) (n r : ℕ) (ω : Ω) :
    highAt I s n r ω ∈ Set.Icc (0:ℝ) (crest s n ω) :=
  ⟨Law.nonneg_E _ (fun _ => highEntry_nn _),
    (Law.mono _ (fun x => highEntry_le (crest_nn ..) (entries_sq s n ω x))).trans_eq
      (Law.const ..)⟩

variable (I) in
theorem high_int (hs : 0 < s) (n r : ℕ) :
    Integrable (highAt I s n r) (law 3 s) :=
  (crest_int hs n).mono' (incoming_meas _ _ _ _).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (high_range ..).1]
                             exact (high_range ..).2)

theorem high_bound {Q : ℝ} (a : 0 < Q) (b : 0 < M) (u : V n / Q < M + 1)
    (e : 12 * logSide n * Q ≤ m) (s : ℝ) (r : ℕ) (ω : Ω) :
    highAt (Fin m) s n r ω ≤ shortCrest s n M ω + (1 / V n) * crest s n ω := by
  let σ := physical s n ω
  let B (x : Fin m → Point 3 n) := ¬Fine.dense σ (pins x) M
  let μ := batch (Fin m) (Point 3 n)
  have v := batch_dense m σ M
  rw [vol_eq] at v
  have z : μ.prob B ≤ 1/V n := v.trans (dense_rate a b u e)
  have t (x : Fin m → Point 3 n) : highEntry (entries s n ω x) ≤
      shortCrest s n M ω + ind (B x)*crest s n ω := by
    have d := (short_bounds s n M ω).1
    by_cases j : B x
    · rw [ind_true j,one_mul]
      exact (highEntry_le (crest_nn ..) (entries_sq s n ω x)).trans (le_add_of_nonneg_left d)
    rw [ind_false j,zero_mul,add_zero]
    exact highEntry_le d (dense_entries (not_not.mp j))
  have g := μ.mono t
  rw [Law.add,Law.const,Law.mul_const] at g
  exact g.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right z (crest_nn ..)))

/-- Largest squared incoming displacement, including inactive labels
and repeated marks, under sampling with replacement. -/
theorem high_small :
    ∀ᶠ s : ℝ in atTop, ∀ R : ℕ → ℕ,
      BatchSmall (fun q n => highMean s n (R n) (logRank q n)) := by
  filter_upwards [choose_crest,crest_slow_all,eventually_gt_atTop 0] with s h g hs
  intro R
  refine BatchSmall.of_nn (fun _ _ => integral_nonneg fun _ => (high_range ..).1) ?_
  intro u p w
  obtain ⟨Q,M,t,j,l⟩ := h u p
  have v := g 1
  simp only [pow_one] at v
  have e := ((volume_small.prod v).prod p).limit
  have y := l.add e
  rw [zero_add] at y
  filter_upwards [logRank_large (((slow_const 12).mul slow_log).mul t)] with q z
  refine ⟨_,y,?_⟩
  filter_upwards [j,z] with n a b
  have g : Integrable (shortCrest s n (M n)) (law 3 s) := by
    simpa only [zero_add,pow_one] using short_int_pow hs n (M n) 0
  have f := (crest_int hs n).const_mul (1 / V n)
  have c := integral_mono (high_int (Fin (logRank q n)) hs n (R n)) (g.add f)
    (high_bound a.1 a.2.1 a.2.2 b s (R n))
  simp only [Pi.add_apply,integral_add g f,integral_const_mul] at c
  rw [← mul_add,mul_comm _ (1 / V n)]
  exact mul_le_mul_of_nonneg_left c (w n)

end Marks

end PD3
