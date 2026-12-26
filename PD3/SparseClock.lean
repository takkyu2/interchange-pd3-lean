module

public import PD3.SparseTest
public import PD3.Macro

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Slots Toth34.Grid
set_option synthInstance.maxSize 512

def allShort (s : ℝ) (n t : ℕ) (T : Finset (Point 3 n)) : Set Ω :=
  {ω | ∀ x ∈ T, (orbitIn (sites 3 n) (box s n ω) x.val).card ≤ t}

theorem allShort_meas (s : ℝ) (n t : ℕ) (T : Finset (Point 3 n)) :
    MeasurableSet (allShort s n t T) :=
  measurable_event s n (fun π => ∀ x ∈ T, (orbitIn (sites 3 n) π x.val).card ≤ t)

theorem mesh_allShort (s : ℝ) (n t : ℕ) (T : Finset (Point 3 n)) :
    Tendsto (fun j =>
      let S := clockSchedule 3 n s j (by decide)
      let p := prior s (bonds 3 n) (bin j)
      (joint p).prob fun w => ∀ x ∈ T, ((S.circuit.deck p).companions w x).card ≤ t)
    atTop (𝓝 ((law 3 s).real (allShort s n t T))) := by
  let P := fun π => ∀ x ∈ T, (orbitIn (sites 3 n) π x.val).card ≤ t
  let Y (w : Words 3 s) := ind (P (Period.transact (endpoint n) (concatenate s w)))
  have a (ω : Ω) : Y (record s (bonds 3 n) ω) = ind (P (box s n ω)) := by
    have eq : concatenate s (record s (bonds 3 n) ω) =
        Period.ordered (bonds 3 n) (pieces s) ω := by
      rw [Period.ordered,← layers_order s,List.flatMap_map]
      rfl
    unfold Y
    rw [eq,funext (Period.torus_action s n ω)]
  have b := bounded_trial_limit s (bonds 3 n) Y (C := 1) (fun w => by
    unfold Y; rw [abs_of_nonneg (ind_mem _).1]; exact (ind_mem _).2)
  have c : (∫ ω, ind (P (box s n ω)) ∂law 3 s) = (law 3 s).real (allShort s n t T) :=
    integral_indicator_one (allShort_meas s n t T)
  simp_rw [a] at b
  rw [c] at b
  apply b.congr'
  refine Eventually.of_forall fun j => ?_
  apply Law.congr
  intro w
  simp only [companions_eq,subtype_length _ _ _ (enact 3 n s j (by decide) w)]
  rfl

theorem physical_sparse {n t : ℕ} {H : Horizon} {a : Levels}
    {G : Ground (Point 3 n)} (h : G.edges = net 3 n)
    {D : Spatial G H} (fit : D.Fits a) {s : ℝ} (hs : 8*H.u ≤ s)
    (T : Finset (Point 3 n)) (ht : D.tests T)
    (hc : (t:ℝ)*max a.N₀ (Levels.count T.card a.δ) ≤ V n / 2) :
    (law 3 s).real (allShort s n t T) ≤ a.δ^T.card := by
  apply le_of_tendsto (mesh_allShort s n t T)
  filter_upwards [pace_exists (bonds 3 n) G H a hs] with j hj
  obtain ⟨r,time,small⟩ := hj
  let C := (clockSchedule 3 n s j (by decide)).circuit
  let p := prior s (bonds 3 n) (bin j)
  have hp := r.onePoint fit (clock_windows 3 n s j (by decide) h time) small
  rw [← vol_eq] at hc
  have hv : max a.N₀ (Levels.count T.card a.δ) ≤ vol (Point 3 n) :=
    max_le fit.initial (by linarith [fit.cap T ht,vol_pos (Point 3 n)])
  exact (C.deck p).sparse_short a D.tests fit.cap fit.few hp (le_max_left ..) hv
    T ht (le_max_right ..) t hc

def SparseTail (s₀ δ : ℝ) (B m : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, s₀ ≤ s → ∀ T : Finset (Point 3 n),
    Sparse (ground 3 n (by decide)) B 2 T →
    ∀ t : ℕ, (t:ℝ) * (1024*(max m T.card:ℕ)/δ) ≤ V n / 2 →
      (law 3 s).real (allShort s n t T) ≤ δ ^ T.card

/-- One set of parameters, uniformly over growing deterministic sparse sets
and cutoffs. The exponent is the number of sites, even beyond the initial
moment order. -/
theorem sparse_tail :
    ∃ (s₀ δ : ℝ) (B m : ℕ), 0 < s₀ ∧ 0 < δ ∧ 4096 * δ < 1 ∧ 100000 ≤ B ∧
      0 < m ∧ SparseTail s₀ δ B m ∧ MassTail s₀ δ m := by
  obtain ⟨B,hb,⟨P⟩⟩ := profile_exists
  refine ⟨8*P.s.u,P.a.δ,B,P.a.m,mul_pos (by norm_num) P.s.up,
    P.a.pos,P.a.small.trans_lt P.a.lt,hb,P.a.mpos,?_,fun m hm =>
      profile_tail hb (profileOrder P m hm)⟩
  filter_upwards [scales hb P.a P.s.R] with n hn
  obtain ⟨hr,J,k,h,r⟩ := hn
  let C := chart 3 n (by decide)
  intro s hs T ht t hc
  apply physical_sparse (G := ground 3 n (by decide)) rfl
    (C.fits h (by decide) (by decide) P r hr) hs T ht
  refine le_trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (Nat.cast_nonneg t)) hc
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_left ..)) (by norm_num)) P.a.pos.le
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right ..)) (by norm_num)) P.a.pos.le

end PD3
