module

public import PD3.GramReference

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks Gap Gap.Wind Pulse VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {s u η : ℝ} {n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}
open Separation
variable {A : ℝ}
open Real
variable {β : ℝ} {α : Fin k → ℝ}

open Stein
variable {a B K : ℝ}

variable {v w : R3} {S : Finset I} {b : I → R3} {G : Fin k → Fin k → ℝ}


theorem avg_sq {f g : Test I} (a : VectorOrder.Small f 1)
    (c : ∀ S ρ x b, (f S ρ x b)^2 ≤ g S ρ x b)
    (p : Integrable (xRead s n r g) (law 3 s)) :
    (avg s n r f)^2 ≤ avg s n r g := by
  have h (ω : Ω) : xRead s n r f ω ^ 2 ≤ xRead s n r g ω :=
    (Probe.mean_sq (batch I (Point 3 n)) _).trans (Law.mono _ fun _ => c ..)
  have v := TailEstimate.integrated (integrable_const (1:ℝ)) p (xRead_int a s n r)
    (fun _ => zero_le_one) (fun ω => (sq_nonneg _).trans (h ω))
    (fun ω => (h ω).trans_eq (one_mul _).symm)
  simpa only [avg,integral_const,probReal_univ,one_smul,one_mul] using v

def direction (d : Fin 3) (a : ℝ) : R3 := fun e => if d = e then a else 0

theorem scalar_dir (d : Fin 3) (a : ℝ) (x : R3) : scalar (direction d a) x = a * x d := by
  simp [scalar,direction,ite_mul]

omit [Fintype I] [DecidableEq I] in
theorem product_dir (d : Fin 3) (a c : ℝ) (S : Finset I) (b : I → R3) :
    productAt (direction d a) (direction d c) S b =
      (a*c) * Z S (fun i => b i d) := by
  unfold productAt Z
  simp only [scalar_dir,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype I] [DecidableEq I] in
theorem gauge_dir (d : Fin 3) (a c K : ℝ) (S : Finset I) (ρ : Equiv.Perm I) (x : I → ℝ)
    (b : I → R3) :
    (gauge K (direction d a) (direction d c) S ρ x b)^2 ≤
      (a*c)^2 * diagLoss I K S ρ x b := by
  refine (pow_le_pow_left₀ (gauge_range ..).1 (min_le_right ..) 2).trans ?_
  rw [sq_abs,product_dir,scalar_dir,show direction d c d = c by simp [direction],
    mul_comm K (a*c),← mul_sub,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun j => (Z S (fun i => b i j) - K)^2) (fun _ _ => sq_nonneg _)
      (mem_univ d)) (sq_nonneg _)

theorem diag_int (hs : 0 < s) (K : ℝ) (n r m : ℕ) :
    Integrable (xRead s n r (diagLoss (Fin m) K)) (law 3 s) :=
  (allAxes_integral hs (f := fun (S : Finset (Fin m)) y => (Z S y - K)^2)
    (empirical_identity hs n r m K).1).1

theorem directional_cost (hs : 0 < s) (d : Fin 3) (a c K : ℝ) (n r m : ℕ) :
    (avg s n r (gauge (I := Fin m) K (direction d a) (direction d c)))^2 ≤
      (a*c)^2 * avg s n r (diagLoss (Fin m) K) := by
  let g : Test (Fin m) := fun S ρ x b => (a*c)^2 * diagLoss (Fin m) K S ρ x b
  have e : xRead s n r g = fun ω => (a*c)^2 * xRead s n r (diagLoss (Fin m) K) ω := by
    funext ω; unfold xRead g; rw [Law.const_mul]
  have h := avg_sq (g := g) (n := n) (r := r) (s := s)
    (gauge_small K (direction d a) (direction d c)) (gauge_dir d a c K)
    (by rw [e]; exact (diag_int hs K n r m).const_mul _)
  unfold avg at *
  rwa [e,integral_const_mul] at h


theorem directional (hs : 0 < s) (g : Diagonal s K R) (d : Fin 3) (a c : ℝ) :
    Calibrated s K R (direction d a) (direction d c) := by
  filter_upwards [g] with q h
  have e := (h.const_mul ((a*c)^2)).sqrt
  rw [mul_zero,sqrt_zero] at e
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ e
  intro n
  rw [Real.norm_eq_abs]
  exact le_sqrt_of_sq_le (by rw [sq_abs]; exact directional_cost hs d a c K n (R n) _)

def component (d : Fin 3) (x : R3) := direction d (x d)

theorem component_scalar (d : Fin 3) (x y : R3) :
    scalar x (component d y) = scalar (direction d (x d)) y := by
  rw [scalar_dir]
  simp [component,scalar,direction,mul_ite]



theorem component_at (d : Fin 3) (x : R3) : component d x d = x d := by
  simp [component,direction]

theorem component_cont (d : Fin 3) : Continuous (component d) := by
  apply continuous_pi
  intro e
  by_cases h : d = e
  · subst e; simp only [component_at]; exact continuous_apply d
  simp only [component,direction,ite_eq_right h]; exact continuous_const

open scoped BoundedContinuousFunction

def AxisEnd (s K : ℝ) (d : Fin 3) : Prop :=
  ∀ k : ℕ, ∀ φ : (Fin k → ℝ × ℝ) →ᵇ ℝ,
    Tendsto (fun n => ∫ ω, φ (fun i =>
      (share s n ω i.val,terminal s n ω i.val d)) ∂law 3 s) atTop
      (𝓝 (∫ z, φ (fun i =>
        (theta 3 s * pd z.1 i.val,bridge K (pd z.1) z.2 i.val 1 d)) ∂target))

theorem axis_end (hs : 0 < s) (g : Diagonal s K R) (h : 0 < theta 3 s)
    (v : MassLimit s) (r : Ranked s) (w : MixtureLaw s R)
    (hK : 0 ≤ K) (d : Fin 3) : AxisEnd s K d := by
  intro j φ
  let root (n : ℕ) (ω : Ω) (i : Fin j) := component d (terminal s n ω i.val)
  let weight (z : Sticks × Noise) (i : Fin j) := theta 3 s * pd z.1 i.val
  let ends (z : Sticks × Noise) (i : Fin j) := component d (bridge K (pd z.1) z.2 i.val 1)
  have a (n : ℕ) : Measurable (fun ω => shares s n ω j) :=
    Measurable.of_eval fun i => share_meas s n i.val
  have b (n : ℕ) : Measurable (root n) := Measurable.of_eval fun i =>
    (component_cont d).measurable.comp (terminal_meas s n i.val)
  have c : Measurable weight := Measurable.of_eval fun i =>
    measurable_const.mul ((measurable_pd_eval i.val).comp measurable_fst)
  have y : Measurable ends := Measurable.of_eval fun i =>
    (component_cont d).measurable.comp (Measurable.of_eval fun l =>
      scalar_measurable K i.val 1 l)
  let f : C((Fin j → ℝ) × (Fin j → R3), Fin j → ℝ × ℝ) :=
    ⟨fun x i => (x.1 i,x.2 i d),by fun_prop⟩
  have t := PD3.Normal.levy_rank (Pn := fun _ => law 3 s) (P' := target) a b c y
    (fun ζ α β => by
      simp only [root,ends,component_scalar]
      exact phase_limit (ζ := fun i => direction d (ζ i d)) h v r w hK
        (fun i l => directional hs g d (ζ i d) (ζ l d)) α β) (φ.compContinuous f)
  simpa only [BoundedContinuousFunction.compContinuous_apply,f,ContinuousMap.coe_mk,
    root,ends,component_at,weight,shares] using t


end Blocks

end PD3
