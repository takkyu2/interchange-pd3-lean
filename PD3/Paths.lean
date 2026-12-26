module

public import PD3.Rank
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

abbrev R3 := Fin 3 → ℝ

/-- On the compact interval the compact-open topology is the uniform topology. -/
abbrev Trajectory := C(unitInterval, R3)

def ramp (u : ℝ) (j k : ℕ) := min 1 (max 0 (u*j - k))

def linearPath (n j : ℕ) (f : ℕ → Loc) : Trajectory where
  toFun u d := (∑ k ∈ range j, ramp u j k * (f k d:ℝ)) / Real.sqrt (V n)
  continuous_toFun := by
    unfold ramp
    apply continuous_pi
    intro i
    fun_prop

def pathAt (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) (x : Loc) : Trajectory :=
  linearPath n (lengthAt s n ω i) fun k => lift s n ω ((box s n ω)^[k] x)

theorem path_meas (s : ℝ) (n i : ℕ) (x : Loc) :
    Measurable (fun ω => pathAt s n ω i x) :=
  measurable_obs s n (fun cs π l =>
    linearPath n (entry cs i).card fun k => l (π^[k] x))

theorem path_begin (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) (x : Loc) :
    pathAt s n ω i x 0 = 0 := by
  ext d
  simp [pathAt,linearPath,ramp]

theorem path_pad {s : ℝ} {n : ℕ} {ω : Ω} {i : ℕ} (hi : (loops s n ω).card ≤ i) (x : Loc) :
    pathAt s n ω i x = 0 := by
  ext u d
  simp [pathAt,linearPath,lengthAt,cycleAt,entry_zero hi]

theorem linearPath_end (n j : ℕ) (f : ℕ → Loc) (d : Fin 3) :
    linearPath n j f 1 d = (((∑ k ∈ range j, f k) d:ℤ):ℝ) / Real.sqrt (V n) := by
  have u (k) (hk : k ∈ range j) : ramp 1 j k = 1 := by
    unfold ramp
    rw [min_eq_left]
    apply le_max_of_le_right
    have h : (k:ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hk))
    linarith
  change (∑ k ∈ range j, ramp 1 j k * (f k d:ℝ)) / Real.sqrt (V n) = _
  rw [Finset.sum_apply d (range j) f,Int.cast_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [u k hk,one_mul]

theorem cycleAt_orbit {s : ℝ} {n : ℕ} {ω : Ω} {i : ℕ} {x : Loc}
    (hx : x ∈ cycleAt s n ω i) :
    x ∈ sites 3 n ∧ orbitIn (sites 3 n) (box s n ω) x = cycleAt s n ω i := by
  by_cases h : i < (loops s n ω).card
  · have e : cycleAt s n ω i ∈ loops s n ω := entry_mem h
    obtain ⟨y,hy,hc⟩ := mem_image.mp e
    rw [←hc] at hx ⊢
    rw [← orbit_fiber (box_inj ..) (box_mem s n ω) y] at hx
    exact mem_filter.mp hx
  simp [cycleAt,entry_zero (not_lt.mp h)] at hx

theorem path_end {s : ℝ} {n : ℕ} {ω : Ω} {i : ℕ} {x : Loc}
    (hx : x ∈ cycleAt s n ω i) (d : Fin 3) :
    pathAt s n ω i x 1 d =
      (D s n ω (cycleAt s n ω i) d:ℝ) / Real.sqrt (V n) := by
  obtain ⟨h,e⟩ := cycleAt_orbit hx
  have p := endpoint_lift s n ω h
  rw [e] at p
  rw [pathAt,linearPath_end]
  exact congrArg (fun z : Loc => (z d:ℝ)/Real.sqrt (V n)) p

theorem linearPath_interp (n j : ℕ) (f : ℕ → Loc) (u : unitInterval) (d : Fin 3)
    (k : ℕ) (hk : k < j) (hl : (k:ℝ) ≤ (u:ℝ)*j) (hu : (u:ℝ)*j ≤ k+1) :
    linearPath n j f u d =
      ((((∑ i ∈ range k, f i) d:ℤ):ℝ) + ((u:ℝ)*j-k) * (f k d:ℝ)) / Real.sqrt (V n) := by
  change (∑ i ∈ range j, ramp u j i * (f i d:ℝ)) / _ = _
  rw [Finset.sum_apply d (range k) f,Int.cast_sum]
  congr 1
  have h : ∑ i ∈ range (k+1), ramp u j i * (f i d:ℝ) =
      ∑ i ∈ range j, ramp u j i * (f i d:ℝ) := by
    refine sum_subset (range_mono hk) (fun i hi nhi => ?_)
    have a : (k:ℝ)+1 ≤ i := by exact_mod_cast (not_lt.mp (mt mem_range.mpr nhi))
    simp [ramp,max_eq_left (show (u:ℝ)*j-i ≤ 0 by linarith)]
  rw [← h,sum_range_succ,show ramp u j k = (u:ℝ)*j-k from
    (by rw [ramp,max_eq_right (by linarith),min_eq_right (by linarith)])]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have a : (i:ℝ)+1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hi))
  rw [ramp,min_eq_left (le_max_of_le_right (by linarith)),one_mul]

theorem path_interp (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) (x : Loc) (u : unitInterval)
    (d : Fin 3) (k : ℕ) (hk : k < lengthAt s n ω i)
    (hl : (k:ℝ) ≤ (u:ℝ)*lengthAt s n ω i) (hu : (u:ℝ)*lengthAt s n ω i ≤ k+1) :
    pathAt s n ω i x u d =
      ((S s n ω x k d:ℝ) + ((u:ℝ)*lengthAt s n ω i-k) *
        (lift s n ω ((box s n ω)^[k] x) d:ℝ)) / Real.sqrt (V n) :=
  linearPath_interp _ _ _ _ _ _ hk hl hu

end PD3
