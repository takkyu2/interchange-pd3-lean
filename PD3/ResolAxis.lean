module

public import PD3.ResolPeriodic
public import PD3.ResolTests
public import PD3.ConductAxis

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Periodic
open Slots Current MeshLift Conduct
set_option synthInstance.maxSize 512
variable {n m : ℕ} {s : ℝ} (v : Fin 3) (x y z : Point 3 n)


def residue (v : Fin 3) (x z : Point 3 n) := (x.val v - z.val v) % ((n:ℤ)+3)

theorem residue_ok :
    0 ≤ residue v x z ∧ residue v x z < (n:ℤ)+3 ∧
      residue v x z ≡ x.val v - z.val v [ZMOD (n:ℤ)+3] :=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega),by simp [Int.ModEq,residue]⟩

def origin (v : Fin 3) (z x : Point 3 n) :=
  Periodic.primitive (((n:ℤ)+3:ℤ):ℝ) (residue v x z)
def tap (v : Fin 3) (x z : Point 3 n) :=
  Periodic.step (((n:ℤ)+3:ℤ):ℝ) (residue v x z)

theorem tap_lip : (side n:ℝ) * |tap v x z - tap v y z| ≤ 36 * (tor n).dist x y := by
  obtain ⟨a,b,h⟩ := residue_ok v x z
  obtain ⟨c,d,g⟩ := residue_ok v y z
  obtain ⟨m,p⟩ := delta_data v y x
  have e := h.sub g
  rw [sub_sub_sub_cancel_right] at e
  rw [(world n).symm] at p
  have i := step_lip (by omega) a b c d (e.trans m.symm) p
  simpa only [tap,side,Int.cast_natCast,Int.cast_add,Int.cast_ofNat,Nat.cast_add,Nat.cast_ofNat]
    using i

theorem origin_step (u : Fin 3) :
    origin v z (move u x) - origin v z x = ind (u = v) * tap v x z := by
  have e : (move u x).val v ≡ bump x.val u 1 v [ZMOD (n:ℤ)+3] :=
    same.mp ((canonical_project _).trans (lands_step x u)) v
  obtain ⟨a,b,h⟩ := residue_ok v x z
  obtain ⟨c,d,g⟩ := residue_ok v (move u x) z
  have t := g.trans (e.sub_right (z.val v))
  by_cases w : u = v
  · subst u
    rw [ind_true rfl,one_mul]
    rw [bump_same,add_sub_right_comm] at t
    exact step_wrap (by omega) a b c d (t.trans (h.symm.add_right 1))
  rw [bump_ne _ (Ne.symm w)] at t
  rw [ind_false w,zero_mul,origin,origin,residue_eq a b c d (t.trans h.symm),sub_self]


theorem axial_table (D : Probe (Indices 3 n s m) (Point 3 n)) (c : D.C = table n s m) :
    D.Axial (tor n) (side n) (MeshLift.direction v) := by
  refine ⟨origin v,tap v,fun z => ?_,tap_lip v,?_⟩
  · simp [tap,residue,Periodic.step]
  intro i z
  rw [c]
  let e := i.2.1
  let x := (bond e).x
  let u := e.val.2
  have a : move u x = (bond e).y := congrArg (fun b => (bond b).y) (recover e)
  change ind (u = v) * tap v x z = origin v z (bond e).y - origin v z x
  rw [← a,origin_step]

end Periodic
end Gap

end PD3
