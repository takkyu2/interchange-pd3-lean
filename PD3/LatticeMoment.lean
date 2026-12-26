module

public import PD3.Envelope
public import Specification

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
variable {s : ℝ}

def boxX (s : ℝ) (n k : ℕ) (d : Fin 3) (ω : Ω) := (S s n ω 0 k d : ℝ)

def latX (s : ℝ) (k : ℕ) (d : Fin 3) (ω : Ω) := ((lattice s ω)^[k] 0 d : ℝ)

theorem boxX_meas (s : ℝ) (n k : ℕ) (d : Fin 3) : Measurable (boxX s n k d) :=
  measurable_obs s n fun _ perm l => (((∑ i ∈ range k, l (perm^[i] 0)) d : ℤ) : ℝ)

theorem latX_meas (s : ℝ) (k : ℕ) (d : Fin 3) : Measurable (latX s k d) :=
  (measurable_of_countable (fun x : Loc => (x d:ℝ))).comp
    (measurable_iterate (measurable_lattice s) 0 k)

theorem latX_agree (hs : 0 < s) (k : ℕ) (d : Fin 3) :
    ∀ᵐ ω ∂law 3 s, ∀ᶠ n : ℕ in atTop, boxX s n k d ω = latX s k d ω :=
  (lattice_path hs k).mono fun _ h => h.mono fun _ e => congrArg (fun x : Loc => (x d:ℝ)) e

theorem coord_radius (x : Loc) (d : Fin 3) : |(x d:ℝ)| ≤ radius x := by
  have h := le_radius x d
  rw [← Int.cast_abs]
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

theorem coord_power_bound (x : Loc) (d : Fin 3) (r : ℕ) :
    ‖(x d:ℝ)^r‖ ≤ (r.factorial:ℝ) * exp (1 * (radius x:ℝ)) := by
  rw [norm_pow,Real.norm_eq_abs,one_mul]
  have h := pow_div_factorial_le_exp (radius x:ℝ) (by positivity) r
  rw [div_le_iff₀ (by positivity),mul_comm] at h
  exact (pow_le_pow_left₀ (abs_nonneg _) (coord_radius ..) _).trans h

theorem coordinate_domination (hs : 0 < s) (k r : ℕ) (d : Fin 3) :
    ∃ B : Ω → ℝ, Integrable B (law 3 s) ∧ ∀ᵐ ω ∂law 3 s,
      ‖latX s k d ω ^ r‖ ≤ B ω ∧ ∀ n, ‖boxX s n k d ω ^ r‖ ≤ B ω := by
  obtain ⟨B,i,b⟩ := path_domination hs k zero_le_one
  refine ⟨fun ω => r.factorial * B ω, i.const_mul _,?_⟩
  filter_upwards [b] with ω h
  exact ⟨(coord_power_bound _ d r).trans (mul_le_mul_of_nonneg_left h.1 (by positivity)),
    fun n => (coord_power_bound _ d r).trans (mul_le_mul_of_nonneg_left (h.2 n) (by positivity))⟩

theorem latX_int (hs : 0 < s) (k r : ℕ) (d : Fin 3) :
    Integrable (fun ω => latX s k d ω ^ r) (law 3 s) := by
  obtain ⟨_,i,b⟩ := coordinate_domination hs k r d
  exact i.mono' ((latX_meas s k d).pow_const _).aestronglyMeasurable
    (b.mono fun _ h => h.1)

theorem boxX_int (hs : 0 < s) (n k r : ℕ) (d : Fin 3) :
    Integrable (fun ω => boxX s n k d ω ^ r) (law 3 s) := by
  obtain ⟨_,i,b⟩ := coordinate_domination hs k r d
  exact i.mono' ((boxX_meas s n k d).pow_const _).aestronglyMeasurable
    (b.mono fun _ h => h.2 n)

theorem infinite_moments (hs : 0 < s) (k r : ℕ) :
    IntegrableOn (fun ω => latticeDisplacement s k ω ^ r) (infiniteOrigin s) (law 3 s) :=
  (latX_int hs k r 0).integrableOn

theorem physical_integrability (hs : 0 < s) (k : ℕ) :
    IntegrableOn (latticeDisplacement s k) (infiniteOrigin s) (law 3 s) ∧
    IntegrableOn (fun ω => latticeDisplacement s k ω ^ 2) (infiniteOrigin s) (law 3 s) :=
  ⟨by simpa using infinite_moments hs k 1,infinite_moments hs k 2⟩

theorem latX_power_limit (hs : 0 < s) (k r : ℕ) (d : Fin 3) :
    Tendsto (fun n => ∫ ω, boxX s n k d ω ^ r ∂law 3 s) atTop
      (𝓝 (∫ ω, latX s k d ω ^ r ∂law 3 s)) := by
  obtain ⟨B,i,b⟩ := coordinate_domination hs k r d
  exact tendsto_integral_of_dominated_convergence B
    (fun n => (boxX_int hs n k r d).aestronglyMeasurable) i
    (fun n => b.mono fun _ h => h.2 n) ((latX_agree hs k d).mono
      fun _ h => tendsto_const_nhds.congr' (h.mono fun _ a => congrArg (· ^ r) a.symm))

theorem displacement_bound (hs : 0 < s) (k r : ℕ) (d : Fin 3) (hr : 0 < r) :
    (∫ ω, latX s k d ω ^ r ∂law 3 s) ≤ (k:ℝ)^r * (r.factorial * jumpExp s) := by
  apply le_of_tendsto (latX_power_limit hs k r d)
  refine Eventually.of_forall fun n => (integral_mono (boxX_int hs n k r d)
    (travel_moments hs n k r hr).1 (fun ω => ?_)).trans (travel_moments hs n k r hr).2
  change boxX s n k d ω ^ r ≤ _
  refine (le_abs_self _).trans ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((coord_radius ..).trans (Nat.cast_le.mpr
    (radius_S s n k ω))) _

end PD3
