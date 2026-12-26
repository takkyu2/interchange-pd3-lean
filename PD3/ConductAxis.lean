module

public import PD3.ConductFlow
public import PD3.ActualScatter

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Slots Current MeshLift Canopy Wind
set_option synthInstance.maxSize 512
variable {n m B J j k r i : ℕ} {s q t p d M : ℝ}

abbrev tor (n : ℕ) := ground 3 n (by decide)
abbrev world (n : ℕ) := chart 3 n (by decide)

variable (v : Fin 3) (x y z : Point 3 n)

def move (v : Fin 3) : Equiv.Perm (Point 3 n) :=
  Equiv.ofBijective (fun x => (bond (outgoing x v)).y)
    (Finite.injective_iff_bijective.mp (LeftInverse.injective
      (g := fun x => predecessor x v) (fun x => incoming (outgoing x v))))

theorem move_step : (tor n).dist x (move v x) ≤ 1 := by
  have e := ((tor n).step x (bond (outgoing x v)) (mem_image.mpr
    ⟨_,mem_univ _,rfl⟩)).2
  change (tor n).dist x (move v x) ≤ (tor n).dist x x + 1 at e
  rwa [(tor n).self x,zero_add] at e

def delta (v : Fin 3) (x y : Point 3 n) : ℤ :=
  ((world n).near (le_refl ((tor n).dist x y))).choose v - x.val v

theorem delta_data : delta v x y ≡ y.val v - x.val v [ZMOD (n:ℤ)+3] ∧
    |delta v x y| ≤ ((tor n).dist x y:ℤ) := by
  obtain ⟨w,h⟩ := ((world n).near (le_refl ((tor n).dist x y))).choose_spec
  exact ⟨(same.mp (w.trans (canonical_project y).symm) v).sub_right _,h.symm v⟩

theorem delta_unique {a : ℤ} (e : a ≡ y.val v - x.val v [ZMOD (n:ℤ)+3])
    (b : |a| + ((tor n).dist x y:ℤ) < (n:ℤ)+3) : delta v x y = a := by
  obtain ⟨r,h⟩ := delta_data v x y
  have z := r.trans e.symm
  have := abs_le.mp h
  have := abs_le.mp (show |a| ≤ |a| from le_rfl)
  rcases lt_trichotomy (delta v x y) a with f|f|f
  · have := Int.le_of_dvd (by omega : 0 < a-delta v x y) (Int.modEq_iff_dvd.mp z)
    omega
  · exact f
  have := Int.le_of_dvd (by omega : 0 < delta v x y-a) (Int.modEq_iff_dvd.mp z.symm)
  omega

def coord (v : Fin 3) (x y : Point 3 n) := (delta v x y : ℝ)

theorem coord_add (b : 2*((tor n).dist x y + (tor n).dist y z) < n+3) :
    coord v x z = coord v x y + coord v y z := by
  obtain ⟨e,h⟩ := delta_data v x y
  obtain ⟨f,l⟩ := delta_data v y z
  have a := e.add f
  rw [show y.val v - x.val v + (z.val v - y.val v) = z.val v - x.val v by ring] at a
  have w := (world n).triangle (le_refl ((tor n).dist x y)) (le_refl ((tor n).dist y z))
  change (tor n).dist x z ≤ _ at w
  have j := abs_add_le (delta v x y) (delta v y z)
  unfold coord
  rw [delta_unique v x z a (by omega),Int.cast_add]

theorem move_coord (u : Fin 3) : coord v x (move u x) = ind (u = v) := by
  have e : (move u x).val v ≡ bump x.val u 1 v [ZMOD (n:ℤ)+3] :=
    same.mp ((canonical_project _).trans (lands_step x u)) v
  have t := e.sub_right (x.val v)
  have w := move_step u x
  unfold coord
  by_cases h : u = v
  · subst u
    simp only [bump_same,add_sub_cancel_left] at t
    rw [delta_unique v x _ t.symm (by simp; omega),Int.cast_one,ind_true rfl]
  simp only [bump_ne _ (Ne.symm h),sub_self] at t
  rw [delta_unique v x _ t.symm (by simp; omega),Int.cast_zero,ind_false h]


theorem primitive (b : 4*(reach B j+2) < side n) (l : Indices 3 n s m)
    (h : (tor n).dist x ((table n s m).circuit.edge l).x ≤ reach B j) :
    coord v x ((table n s m).circuit.edge l).y - coord v x ((table n s m).circuit.edge l).x =
      MeshLift.direction v l := by
  let e := l.2.1
  let y := (bond e).x
  let u := e.val.2
  have e₀ : move u y = (bond e).y := congrArg (fun b => (bond b).y) (recover e)
  change coord v x (bond e).y - coord v x y = ind (u = v)
  change (tor n).dist x y ≤ reach B j at h
  unfold side at b
  rw [← e₀,coord_add v x y _ (by have := move_step u y; omega),move_coord,add_sub_cancel_left]

theorem unit_inc (b : 4*(reach B j+2) < side n)
    (h : (tor n).dist (move v x) z ≤ scale B j + 16) :
    coord v x z = 1 + coord v (move v x) z := by
  have m := move_step v x
  unfold side reach radius at b
  rw [coord_add v x (move v x) z (by omega),move_coord,ind_true rfl]


end Conduct
end Gap

end PD3
