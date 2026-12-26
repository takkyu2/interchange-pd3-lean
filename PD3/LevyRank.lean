module

public import PD3.NormalSignal
public import PD3.LevyCos

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Normal
open Blocks
open scoped BoundedContinuousFunction RealInnerProductSpace
variable {k : ℕ} {J : Type} [Fintype J]
  {W W' : Type} [MeasurableSpace W] [MeasurableSpace W']
  {P : Measure W} [IsProbabilityMeasure P] {P' : Measure W'} [IsProbabilityMeasure P']

abbrev Combined (k : ℕ) (J : Type) [Fintype J] := EuclideanSpace ℝ (Fin k ⊕ J × Fin 3)

def bundle (x : Fin k → ℝ) (y : J → R3) : Combined k J :=
  WithLp.toLp 2 (Sum.elim x (fun j => y j.1 j.2))

def scalars (v : Combined k J) (i : Fin k) := v (.inl i)
def vectors (v : Combined k J) (i : J) (d : Fin 3) := v (.inr (i,d))

theorem bundle_meas {x : W → Fin k → ℝ} {y : W → J → R3}
    (a : Measurable x) (b : Measurable y) :
    Measurable (fun w => bundle (x w) (y w)) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  refine Measurable.of_eval fun i => ?_
  cases i with
  | inl i => exact (measurable_pi_apply i).comp a
  | inr j => exact (measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp b)

theorem bundle_pair (x : Fin k → ℝ) (y : J → R3) (t : Combined k J) (β : ℝ) :
    ⟪bundle x y,t⟫ + β =
      (∑ j, scalar (vectors t j) (y j)) + phase (scalars t) β x := by
  rw [PiLp.inner_apply,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,Real.inner_apply,bundle,WithLp.ofLp_toLp,
    Sum.elim_inl,Sum.elim_inr,vectors,scalar,scalars,phase,mul_comm]
  ring

def recover : C(Combined k J, (Fin k → ℝ) × (J → R3)) :=
  ⟨fun v => (scalars v,vectors v),by unfold scalars vectors; fun_prop⟩

theorem levy_rank {Wn : ℕ → Type} [∀ n, MeasurableSpace (Wn n)]
    {Pn : ∀ n, Measure (Wn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {x : ∀ n, Wn n → Fin k → ℝ} {y : ∀ n, Wn n → J → R3}
    {v : W' → Fin k → ℝ} {z : W' → J → R3}
    (a : ∀ n, Measurable (x n)) (b : ∀ n, Measurable (y n))
    (c : Measurable v) (d : Measurable z)
    (h : ∀ (ζ : J → R3) (α : Fin k → ℝ) (β : ℝ),
      Tendsto (fun n => ∫ w, Real.cos ((∑ j, scalar (ζ j) (y n w j)) +
        phase α β (x n w)) ∂Pn n) atTop
        (𝓝 (∫ w, Real.cos ((∑ j, scalar (ζ j) (z w j)) + phase α β (v w)) ∂P')))
    (φ : (Fin k → ℝ) × (J → R3) →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, φ (x n w,y n w) ∂Pn n) atTop
      (𝓝 (∫ w, φ (v w,z w) ∂P')) := by
  refine levy_cos (Pn := Pn) (P' := P') (fun n => bundle_meas (a n) (b n))
    (bundle_meas c d) ?_ (φ.compContinuous recover)
  intro t β
  simp_rw [bundle_pair]
  exact h (vectors t) (scalars t) β


def EndPhase (s K : ℝ) :=
  ∀ (k : ℕ) (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ),
    Tendsto (fun n => ∫ ω, observed s n ζ α β ω ∂law 3 s) atTop
      (𝓝 (∫ z, terminalTest (theta 3 s) K ζ α β z ∂target))

theorem end_iff (s K : ℝ) : RankedEnds s K ↔ EndPhase s K := by
  constructor
  · intro a j ζ α β
    let f (x : Fin j → ℝ × R3) :=
      Real.cos ((∑ i, scalar (ζ i) (x i).2) + phase α β (fun i => (x i).1))
    have b : Continuous f := by unfold f scalar phase; fun_prop
    exact a j (bounded f b fun _ => Real.abs_cos_le_one _)
  intro t j φ
  let root (n : ℕ) (ω : Ω) (i : Fin j) := terminal s n ω i.val
  let weight (z : Sticks × Noise) (i : Fin j) := theta 3 s * pd z.1 i.val
  let ends (z : Sticks × Noise) (i : Fin j) := bridge K (pd z.1) z.2 i.val 1
  have a (n : ℕ) : Measurable (fun ω => shares s n ω j) :=
    Measurable.of_eval fun i => share_meas s n i.val
  have b (n : ℕ) : Measurable (root n) := Measurable.of_eval fun i => terminal_meas s n i.val
  have c : Measurable weight := Measurable.of_eval fun i =>
    measurable_const.mul ((measurable_pd_eval i.val).comp measurable_fst)
  have d : Measurable ends := Measurable.of_eval fun i =>
    Measurable.of_eval fun l => scalar_measurable K i.val 1 l
  let f : C((Fin j → ℝ) × (Fin j → R3), Fin j → ℝ × R3) :=
    ⟨fun x i => (x.1 i,x.2 i),by fun_prop⟩
  exact levy_rank (Pn := fun _ => law 3 s) (P' := target) a b c d (t j) (φ.compContinuous f)


end Normal

end PD3
