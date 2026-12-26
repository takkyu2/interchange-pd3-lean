module

public import PD3.HarmonicBoard

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Harmonic

open Toth34.Route Toth34.Grid Conduct Canopy

open Wind CurrentBand Slots MeshLift
set_option synthInstance.maxSize 512
variable {n m h : ℕ} {s p q t ρ M : ℝ}

open Current
variable {B r k R : ℕ} {δ : ℝ} {o : draw n s m} {l l' : List (Indices 3 n s m)}

def base (p : ℝ) (o : draw n s m) :=
  Probe.mk (table n s m) (Flags.rates p o.2.1) o.1 ∅
    (if h : o.1.Nonempty then h.choose else (world n).proj 0) o.2.2

theorem many_pins (v : stage B r p M l o) : o.1.Nonempty := by
  by_contra! u
  obtain ⟨y,hy⟩ := v.1.2 ((world n).proj 0)
  have e := (clear_site hy.1).1
  simp [u,face,Live] at e

theorem sites_base (e : o.1.Nonempty) (p : ℝ) :
    insert (base p o).x (base p o).A = o.1 := by
  simp only [base,dite_eq_left e,insert_eq_of_mem e.choose_spec]

theorem barriers_base (e : o.1.Nonempty) (p : ℝ) (l : List (Indices 3 n s m)) :
    barriers (base p o) (tor n) l (32*s/p) o.2.1 = Conduct.obstacles p l o := by
  rw [Conduct.barriers,sites_base e]
  rfl

theorem canopy_base (e : o.1.Nonempty) (p : ℝ) (l : List (Indices 3 n s m)) (B r : ℕ) :
    canopy (base p o) (tor n) l (32*s/p) (chance s m) (B^r) o.2.1 = fog r B p l o := by
  rw [canopy,sites_base e]
  rfl

theorem flow_base (e : o.1.Nonempty) (p : ℝ) (i : Fin 3) :
    (base p o).current (direction i) = sceneFlow i o := by
  have h := sites_base e p
  change (Rewind.board o.1 ∅ (base p o).x o.2.2).current (direction i) = _
  rw [← field_sample]
  change insert (base p o).x o.1 = o.1 at h
  rw [h]
  rfl

theorem stage_force (g : RangeOK B (side n) (Gap.level B n)) (a : Ample B)
    (m₀ : testLevel n+r+7 ≤ Gap.level B n) (b : 16 ≤ B^r)
    (n₀ : 3 ≤ n) (end₀ : Tent.RangeEnd (side n) (lastLevel n)) (c : 2*tariff B ≤ 2^k)
    (hs : 0 < s) (hp : 0 < p) (half : p ≤ 1/2) (hq : 0 ≤ chance s m)
    (ord : (table n s m).order = l ++ l') (v : stage B r p M l o)
    (z : 0 < (joint (Flags.rates p o.2.1)).mass o.2.2)
    (i : Fin 3) (u : Vertex n s m → ℝ)
    (zero : ∀ z ∈ (base p o).cut, u z = 0) (idle : (base p o).Idle o.2.1 u) :
    refreshed (base p o) (direction i) u ^ 2 ≤
      payoff B r k p M l i o * (base p o).bareWork u := by
  let D := base p o
  have t : Thin D o.2.1 p := ⟨z,rfl,hp,half⟩
  have e : 0 ≤ 32*s/p := by positivity
  have edges (i) : D.C.edge i ∈ (tor n).edges := mem_image.mpr ⟨i.2.1,mem_univ _,rfl⟩
  have h := many_pins v
  obtain ⟨ψ,η,hψ,hη⟩ := plan (world n) D g m₀ b (l := l) (K := 32*s/p)
    (h := o.2.1) (q := chance s m) (by rw [barriers_base h]; exact v.1)
    (by rw [canopy_base h]; exact v.2.1)
  have w := action_bound (world n) D g a m₀ b hq edges hη (sectioned_table n₀ i D rfl)
    u zero hψ c (top_fine n) end₀ t idle v.2.2 e ord
  unfold D at w
  rw [barriers_base h,canopy_base h,flow_base h] at w
  apply w.trans (mul_le_mul_of_nonneg_right _ (D.bare_nonneg u))
  have mn : 0 ≤ M := zero_le_one.trans ((one_weight ..).trans (v.2.2 D.x))
  unfold payoff
  exact (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 32)
    (effort_nn (world n) _ _ _ _ _ _ e mn hp ..)).trans (le_add_of_nonneg_left
      (by unfold sumW; positivity))

theorem stage_interior (g : RangeOK B (side n) (Gap.level B n)) (a : Ample B)
    (m₀ : testLevel n+r+7 ≤ Gap.level B n) (b : 16 ≤ B^r)
    (n₀ : 3 ≤ n) (end₀ : Tent.RangeEnd (side n) (lastLevel n)) (c : 2*tariff B ≤ 2^k)
    (hs : 0 < s) (hp : 0 < p) (half : p ≤ 1/2) (hq : 0 ≤ chance s m)
    (ord : (table n s m).order = l ++ l') (v : stage B r p M l o)
    (z : 0 < (joint (Flags.rates p o.2.1)).mass o.2.2)
    (vr : 0 < R) (bb : 2*(R+2) < side n) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (u : Point 3 n → Vertex n s m → ℝ)
    (h : ∀ y, Caloric (base p o).bare (base p o).p (around R y) (u y))
    (e : ∀ y, ∀ z ∈ (base p o).cut, 0 < rise (around R y z) → u y z = 0) :
    (∑ y, loss (base p o).bare (base p o).p R δ (around R y) (u y)) ≤
      δ * (500*((2*(R:ℝ)+1)^3) * (∑ i, payoff B r k p M l i o) +
        2501 * (∑ y, expense (base p o).bare (base p o).p moving (around R y) (u y))) := by
  have mn : 0 ≤ M := zero_le_one.trans
    ((one_weight ..).trans (v.2.2 (base p o).x))
  have t : Thin (base p o) o.2.1 p := ⟨z,rfl,hp,half⟩
  exact board_interior rfl vr bb hd hu t h e _ (fun i => payoff_nn B r k hs hp mn l i o)
    (stage_force g a m₀ b n₀ end₀ c hs hp half hq ord v z)

end Gap.Harmonic

end PD3
