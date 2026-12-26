module

public import PD3.Orbits
public import PD3.SliceArc

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Slots
set_option synthInstance.maxSize 512

abbrev State (n : ℕ) := Equiv.Perm (Point 3 n)

/-- Restriction to the physical torus. The fallback branch makes the
definition total on maps that do not permute the chosen sites. -/
def restrictBox (n : ℕ) (f : Loc → Loc) : State n :=
  if h : ∃ σ : State n, ∀ x, (σ x).val = f x.val then Classical.choose h else Equiv.refl _

theorem restriction {n : ℕ} {f : Loc → Loc} {σ : State n}
    (h : ∀ x, (σ x).val = f x.val) : restrictBox n f = σ := by
  have v : ∃ α : State n, ∀ x, (α x).val = f x.val := ⟨σ,h⟩
  unfold restrictBox
  rw [dite_eq_left v]
  exact Equiv.ext fun x => Subtype.ext ((Classical.choose_spec v x).trans (h x).symm)

def physical (s : ℝ) (n : ℕ) (ω : Ω) := restrictBox n (box s n ω)

theorem value_physical (s : ℝ) (n : ℕ) (ω : Ω) (x : Point 3 n) :
    (physical s n ω x).val = box s n ω x.val := by
  let f : Point 3 n → Point 3 n := fun z => ⟨box s n ω z.val,box_mem s n ω _ z.property⟩
  have j : Injective f := fun _ _ e =>
    Subtype.ext (box_inj s n ω (congrArg Subtype.val e))
  let σ : State n := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp j)
  rw [physical,restriction (σ := σ) (f := box s n ω) (fun _ => rfl)]
  rfl

theorem iterate_physical (s : ℝ) (n : ℕ) (ω : Ω) (x : Point 3 n) (k : ℕ) :
    ((physical s n ω)^[k] x).val = (box s n ω)^[k] x.val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',value_physical,ih,iterate_succ_apply']

theorem state_int (s : ℝ) (n : ℕ) (σ : State n) :
    Integrable (fun ω => ind (physical s n ω = σ)) (law 3 s) := by
  have y : Measurable (fun ω => ind (physical s n ω = σ)) :=
    fun A _ => measurable_event s n (fun f => ind (restrictBox n f = σ) ∈ A)
  exact (integrable_const (1:ℝ)).mono' y.aestronglyMeasurable (ae_of_all _ fun _ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (ind_mem _).1]
    exact (ind_mem _).2)

def spatialLaw (s : ℝ) (n : ℕ) : Law (State n) where
  mass σ := ∫ ω, ind (physical s n ω = σ) ∂law 3 s
  nonneg _ := integral_nonneg (fun _ => (ind_mem _).1)
  norm := by
    rw [← integral_finsetSum _ (fun σ _ => state_int s n σ)]
    have q (ω : Ω) : (∑ σ : State n, ind (physical s n ω = σ)) = 1 := by
      rw [sum_eq_single (physical s n ω)]
      · exact ind_true rfl
      · exact fun _ _ b => ind_false b.symm
      simp
    simp_rw [q]
    simp

theorem spatial_E (s : ℝ) (n : ℕ) (F : State n → ℝ) :
    (spatialLaw s n).E F = ∫ ω, F (physical s n ω) ∂law 3 s := by
  change (∑ σ, (∫ ω, ind (physical s n ω = σ) ∂law 3 s)*F σ) = _
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun σ _ => (state_int s n σ).mul_const (F σ))]
  simp [ind]

theorem mesh_score (s : ℝ) (n : ℕ) (F : State n → ℝ) (h : ∀ σ, |F σ| ≤ 1) :
    Tendsto (fun j =>
      let S := clockSchedule 3 n s j (by decide)
      let p := prior s (bonds 3 n) (bin j)
      (joint p).E (fun w => F (turn S w))) atTop (𝓝 ((spatialLaw s n).E F)) := by
  let Y (w : Words 3 s) :=
    F (restrictBox n (Period.transact (endpoint n) (concatenate s w)))
  have a (ω : Ω) : Y (record s (bonds 3 n) ω) = F (physical s n ω) := by
    have eq : concatenate s (record s (bonds 3 n) ω) =
        Period.ordered (bonds 3 n) (pieces s) ω := by
      rw [Period.ordered,← layers_order s,List.flatMap_map]
      rfl
    unfold Y physical
    rw [eq,funext (Period.torus_action s n ω)]
  have b := bounded_trial_limit s (bonds 3 n) Y (fun _ => h _)
  simp_rw [a] at b
  rw [spatial_E]
  apply b.congr'
  refine Eventually.of_forall fun j => ?_
  apply Law.congr
  intro w
  exact congrArg F (restriction (σ := turn (clockSchedule 3 n s j (by decide)) w)
    (f := Period.transact (endpoint n) (concatenate s (approx s (bonds 3 n) j w)))
    (enact 3 n s j (by decide) w))

end PD3
