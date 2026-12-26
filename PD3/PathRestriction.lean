module

public import PD3.PathTight

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open scoped BoundedContinuousFunction NNReal
variable {k D : ℕ} {x y : Observation k} {u v : unitInterval} {s K : ℝ}

abbrev gridSize (k D : ℕ) := Fintype.card (Fin k × Fin (D+1))
abbrev Frame (k D : ℕ) := (Fin k → ℝ) × (Fin (gridSize k D) → R3)

def meshIndex (k D : ℕ) := Fintype.equivFin (Fin k × Fin (D+1))

def mesh (k D : ℕ) : C(Observation k, Frame k D) :=
  slices (fun j => ((meshIndex k D).symm j).1)
    (fun j => node D ((meshIndex k D).symm j).2.val)

def osc (D : ℕ) (x : Observation k) := read (wobble D) x

theorem osc_unit (D : ℕ) (x : Observation k) : osc D x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨wobble_nn D (fun i => (x i).1) _,(le_abs_self _).trans (read_bound wobble_light x)⟩

theorem osc_continuous (D : ℕ) : Continuous (osc (k := k) D) :=
  (read_lip wobble_stable (by norm_num)).continuous

theorem mesh_hit (x : Observation k) (i : Fin k) (j : Fin (D+1)) :
    (mesh k D x).2 (meshIndex k D (i,j)) = (x i).2 (node D j.val) := by
  simp only [mesh,slices,ContinuousMap.coe_mk,Equiv.symm_apply_apply]

theorem osc_controls (a : osc D x < 1) (i : Fin k)
    (h : |(u:ℝ) - v| ≤ 1/(D:ℝ)) : dist ((x i).2 u) ((x i).2 v) ≤ osc D x := by
  refine (dist_pi_le_iff (osc_unit D x).1).mpr fun d => ?_
  rw [Real.dist_eq]
  exact (min_le_iff.mp (wobble_at (f := fun j t => (x j).2 t)
    (fun j => (x j).1) i d h)).resolve_left a.not_ge

theorem mesh_close (p : 0 < D) (a : osc D x < 1) (b : osc D y < 1) :
    dist x y ≤ dist (mesh k D x) (mesh k D y) + osc D x + osc D y := by
  let L := dist (mesh k D x) (mesh k D y)
  have q : 0 ≤ L := dist_nonneg
  have c := (osc_unit D x).1
  have d := (osc_unit D y).1
  have l : dist (mesh k D x).1 (mesh k D y).1 ≤ L ∧
      dist (mesh k D x).2 (mesh k D y).2 ≤ L :=
    max_le_iff.mp (by rw [← Prod.dist_eq])
  refine (dist_pi_le_iff (add_nonneg (add_nonneg q c) d)).mpr fun i => ?_
  rw [Prod.dist_eq]
  refine max_le ((dist_le_pi_dist _ _ i).trans (l.1.trans
    ((le_add_of_nonneg_right c).trans (le_add_of_nonneg_right d)))) ?_
  refine ContinuousMap.dist_le_iff_of_nonempty.mpr fun u => ?_
  let j : Fin (D+1) := ⟨tick u D,Nat.lt_succ_of_le (tick_le u D)⟩
  have t := (dist_le_pi_dist _ _ (meshIndex k D (i,j))).trans l.2
  rw [mesh_hit,mesh_hit] at t
  have e := osc_controls a i (node_dist p u)
  have f := osc_controls b i (node_dist p u)
  rw [dist_comm] at f
  refine (dist_triangle4 _ ((x i).2 (node D j.val)) ((y i).2 (node D j.val)) _).trans ?_
  exact (add_le_add (add_le_add e t) f).trans_eq (by rw [add_comm (osc D x)])


theorem clipped_dist (p : 0 < D) (x y : Observation k) :
    min 1 (dist x y) ≤
      min 1 (dist (mesh k D x) (mesh k D y)) + osc D x + osc D y := by
  have t := (osc_unit D x).1
  have q := (osc_unit D y).1
  let L := dist (mesh k D x) (mesh k D y)
  have a : 0 ≤ L := dist_nonneg
  rcases le_or_gt 1 L with h|h
  · rw [min_eq_left h]
    exact (min_le_left ..).trans ((le_add_of_nonneg_right t).trans (le_add_of_nonneg_right q))
  rw [min_eq_right h.le]
  rcases le_or_gt 1 (osc D x) with i|i
  · exact (min_le_left ..).trans (i.trans
      ((le_add_of_nonneg_left a).trans (le_add_of_nonneg_right q)))
  rcases le_or_gt 1 (osc D y) with j|j
  · exact (min_le_left ..).trans (j.trans (le_add_of_nonneg_left (add_nonneg a t)))
  exact (min_le_right ..).trans (mesh_close p i j)

theorem osc_zero (x : Observation k) :
    Tendsto (fun D => osc D x) atTop (𝓝 0) := by
  let f (u : unitInterval) (i : Fin k) := (x i).2 u
  have c : Continuous f := by unfold f; fun_prop
  have t : Tendsto (fun D : ℕ => 1/(D:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨δ,d,g⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous c) (ε/2) (by positivity)
  filter_upwards [t.eventually (gt_mem_nhds d)] with D h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (osc_unit D x).1]
  refine lt_of_le_of_lt ?_ (half_lt_self p)
  refine wobble_le (fun i => (x i).1) (by positivity) ?_
  intro i u v d h₀
  have j : dist u v < δ := by rw [Subtype.dist_eq,Real.dist_eq]; exact h₀.trans_lt h
  refine (min_le_right ..).trans ?_
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist _ _ d).trans ((dist_le_pi_dist _ _ i).trans (g j).le)

end ArcRoot

end PD3
