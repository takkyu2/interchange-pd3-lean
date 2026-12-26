module

public import PD3.MatchShift

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Current Conduct Canopy
set_option synthInstance.maxSize 512
namespace Panel
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H K : ℕ} {x y : X}
  {L p : ℝ} {D : Probe I X} {l m : List I}
  {h : I → Bool} {u : I × X → ℝ} {z : I × X}

open Probe.Layout Pool
variable (C : Chart 3 N G) (D : Probe I X) {K' q : ℝ} {f : I → ℝ} {ψ : X → X} {η : X → ℕ}

theorem cancel_loops (g : RangeOK B N J) (a : Ample B) (m₀ : j+1+r+4 ≤ J)
    (b : 16 ≤ B^r) (hq : 0 ≤ q) (edges : ∀ i, D.C.edge i ∈ G.edges)
    (v : routes C D B J j r l K' q h ψ η)
    (sec : D.Sectioned G N f) (u : I × X → ℝ) :
    ∃ c : I × X → ℝ, (∑ z ∈ D.unmarkedᶜ, stepCharge D f z * c z) = 0 ∧
      ∀ z ∉ D.unmarked,
      ((∃ t, visitFree C B J (B^r) (canopy D G l K' q (B^r) h) (D.truePerm^[t] z)) →
          c z = 0) ∧
      ∀ y, G.dist z.2 y ≤ 1 →
        |u z - D.potentialAt u (ψ y) - c z| ≤ radiusAt D G B r l K' h η u z.2 := by
  let W := canopy D G l K' q (B^r) h
  let Q (z : I × X) := ∃ t, visitFree C B J (B^r) W (D.truePerm^[t] z)
  let P (Y : Finset (I × X)) (p : ℝ) :=
    (∑ z ∈ Y, stepCharge D f z) * p = 0 ∧
    ∀ z ∈ Y, (Q z → p = 0) ∧ ∀ y, G.dist z.2 y ≤ 1 →
      (u z - D.potentialAt u (ψ y) - p)^2 ≤ localTravel D G B r l K' h η u z.2
  let S := internal D.truePerm D.unmarked
  have ok (Y) (hy : Y ∈ S) : ∃ p, P Y p := by
    obtain ⟨d,c⟩ := internal_iff.mp hy
    have live : ∀ z ∈ Y, z ∉ D.unmarked :=
      fun z hz => mem_compl.mp ((opposite_loops (D := D)).symm ▸ d hz)
    by_cases hit : ∃ w ∈ Y, visitFree C B J (B^r) W w
    · obtain ⟨w,hw,t⟩ := hit
      refine ⟨0,mul_zero _,fun z hz => ⟨fun _ => rfl,fun y dy => ?_⟩⟩
      rw [sub_zero]
      obtain ⟨n,e⟩ := Probe.Layout.escaped c hz hw
      exact approach C D g a (k := η z.2 + 1+r) (by have := (v z.2).1; omega)
        b rfl hq edges (v z.2).2.1 (live z hz) dy ⟨n,by rwa [e]⟩ u
    obtain ⟨p,bp,hp⟩ := loop_correction C D g a m₀ b hq edges v sec u c live
    refine ⟨p,bp,fun z hz => ⟨?_,hp z hz⟩⟩
    rintro ⟨n,t⟩
    exact False.elim (hit ⟨_,iterate_mem (fun x k => (c.1 x).mpr k) hz n,t⟩)
  let d (Y) := if hy : Y ∈ S then (ok Y hy).choose else 0
  have hd (Y) (hy : Y ∈ S) : P Y (d Y) := by
    rw [show d Y = _ from dite_eq_left hy]
    exact (ok Y hy).choose_spec
  let c (z) := d (orbitIn univ D.truePerm z)
  have eq (Y) (hy : Y ∈ S) (z) (hz : z ∈ Y) : c z = d Y :=
    congrArg d ((internal_iff.mp hy).2.is_orbit hz).symm
  refine ⟨c,?_,fun z hz => ?_⟩
  · rw [opposite_loops,← internal_sum]
    apply sum_eq_zero
    intro Y hy
    rw [sum_congr rfl (fun z h => congrArg (stepCharge D f z * ·) (eq Y hy z h)),
      ← sum_mul]
    exact (hd Y hy).1
  obtain ⟨Y,⟨hy,zy⟩,_⟩ := one_cycle (π := D.truePerm) (P := D.unmarked)
    (z := z) (by rw [← opposite_loops]; exact mem_compl.mpr hz)
  rw [eq Y hy z zy]
  obtain ⟨e,t⟩ := (hd Y hy).2 z zy
  refine ⟨e,fun y dy => le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)⟩
  rw [sq_abs,radius_sq]
  exact t y dy

end Panel
end Gap.Sync

end PD3
