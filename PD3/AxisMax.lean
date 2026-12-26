module

public import PD3.AxisWord
public import PD3.PhysicalShuffle

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Axis
open ProbabilityTheory
set_option synthInstance.maxSize 512
variable {s : ℝ} {n k t r : ℕ} {ω : Ω} {d : Fin 3}

open TraceArc PD3.Dyadic Gap.Wind

theorem sup_rotate (d : Fin 3) (n : ℕ) {f g : Loc → ℝ}
    (u : ∀ x, f (rot d x) = g x) :
    (sites 3 n).sup' (sites_nonempty n) f = (sites 3 n).sup' (sites_nonempty n) g := by
  apply le_antisymm
  · refine sup'_le _ _ fun x hx => ?_
    have z := le_sup' g (rot_site d hx)
    rwa [← u,rot_twice] at z
  exact sup'_le _ _ fun x hx => (u x).symm.le.trans (le_sup' f (rot_site d hx))

theorem rot_iterate (d : Fin 3) (f : Loc → Loc) (t : ℕ) (x : Loc) :
    (conjugate d f)^[t] (rot d x) = rot d (f^[t] x) := by
  have l : Semiconj (rot d) f (conjugate d f) := by intro x; simp [conjugate]
  exact (l.iterate_right t x).symm

theorem rot_orbit (d : Fin 3) (f : Loc → Loc) (n : ℕ) (x : Loc) :
    orbitIn (sites 3 n) (conjugate d f) (rot d x) =
      (orbitIn (sites 3 n) f x).image (rot d) := by
  ext y
  simp only [orbitIn,mem_filter,mem_image]
  constructor
  · rintro ⟨hy,t,rfl⟩
    rw [rot_iterate] at *
    exact ⟨_,⟨by simpa only [rot_twice] using rot_site d hy,⟨t,rfl⟩⟩,rfl⟩
  rintro ⟨_,⟨hy,t,rfl⟩,rfl⟩
  exact ⟨rot_site d hy,t,rot_iterate ..⟩

theorem rot_last (d : Fin 3) (f : Loc → Loc) (n : ℕ) (x : Loc) :
    lastTime n (conjugate d f) (rot d x) = lastTime n f x := by
  rw [lastTime,lastTime,rot_orbit,card_image_of_injective _ (rot_inj d)]

theorem rot_step (d : Fin 3) (g : Loc → Loc) (x : Loc) :
    conjugate d g (rot d x) 0 = g x d := by
  simp only [conjugate,comp_apply,rot_twice]
  simp [rot]

theorem rot_path (d : Fin 3) (f g : Loc → Loc) (x : Loc) (t : ℕ) :
    (∑ i ∈ range t, conjugate d g ((conjugate d f)^[i] (rot d x))) 0 =
      (∑ i ∈ range t, g (f^[i] x)) d := by
  rw [Finset.sum_apply 0 (range t) (fun i => conjugate d g ((conjugate d f)^[i] (rot d x))),
    Finset.sum_apply d (range t) (fun i => g (f^[i] x))]
  simp only [rot_iterate,rot_step]

theorem short_law (hs : 0 < s) (n M : ℕ) (d : Fin 3) :
    IdentDistrib (shortMax s n M 0) (shortMax s n M d) (law 3 s) (law 3 s) := by
  let F (f g : Loc → Loc) := (sites 3 n).sup' (sites_nonempty n) fun x =>
    (range (min M (lastTime n f x)+1)).sup' (included _) fun j =>
      |(((∑ i ∈ range j, g (f^[i] x)) 0:ℤ):ℝ)|
  have e : (fun ω => F (conjugate d (box s n ω)) (conjugate d (lift s n ω))) =
      shortMax s n M d := by
    funext ω
    unfold F shortMax S
    apply sup_rotate d n
    intro x
    simp only [rot_last,rot_path]
  have a := clock_iso hs n d F
  rw [e] at a
  exact a

theorem peak_law (hs : 0 < s) (n : ℕ) (d : Fin 3) :
    IdentDistrib (peak s n 0) (peak s n d) (law 3 s) (law 3 s) := by
  let F (f : Loc → Loc) := (sites 3 n).sup' (sites_nonempty n) fun x => |(f x 0:ℝ)|
  have e : (fun ω => F (conjugate d (lift s n ω))) = peak s n d := by
    funext ω
    apply sup_rotate d n
    intro x
    simp only [rot_step]
  have a := clock_iso hs n d (fun _ => F)
  rw [e] at a
  exact a

def large (s : ℝ) (n : ℕ) (d : Fin 3) (ω : Ω) := ind (logSide n ^ 2 < peak s n d ω)

theorem large_law (hs : 0 < s) (n : ℕ) (d : Fin 3) :
    IdentDistrib (largeLeg s n) (large s n d) (law 3 s) (law 3 s) := by
  let f : ℝ → ℝ := fun x => ind (logSide n ^ 2 < x)
  have e : Measurable f := measurable_const.indicator
    (measurableSet_lt (measurable_const (a := logSide n ^ 2)) measurable_id)
  exact (peak_law hs n d).comp e

theorem short_square (hs : 0 < s) (n M : ℕ) (d : Fin 3) :
    IdentDistrib (shortCrest s n M) (fun ω => shortMax s n M d ω ^ 2 / V n)
      (law 3 s) (law 3 s) :=
  (short_law hs n M d).sq.div_const _



end Axis

end PD3
