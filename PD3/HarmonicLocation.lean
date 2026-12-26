module

public import PD3.HarmonicAverage
public import PD3.ConductAxis

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Harmonic

open Toth34.Route Toth34.Grid Toth34.Slots Conduct MeshLift Current
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m R : ℕ} {o x y : Point 3 n}

def location (R : ℕ) (o x : Point 3 n) : Harmonic.Coord :=
  fun i => (R:ℝ)⁻¹ * coord i o x

theorem location_close (p : 0 < R) (h : 0 < rise (location R o x)) :
    (tor n).dist o x ≤ R := by
  let a := (world n).near (le_refl ((tor n).dist o x))
  have v : Close R a.choose ((world n).root o) := by
    intro i
    change |delta i o x| ≤ (R:ℤ)
    have b := coord_bound h i
    change |(R:ℝ)⁻¹ * (delta i o x:ℝ)| ≤ 1 at b
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < (R:ℝ)⁻¹),
      inv_mul_le_iff₀ (by positivity : (0:ℝ) < R),mul_one] at b
    exact_mod_cast b
  simpa only [(world n).repr,a.choose_spec.1] using (world n).project v.symm

theorem location_inner (p : 0 < R) (h : 4 * (tor n).dist o x ≤ R) :
    1 ≤ 2 * Harmonic.bump (location R o x) := by
  apply inner_bound
  intro i
  have g := (delta_data i o x).2
  rw [location,abs_mul,abs_of_pos (by positivity : (0:ℝ) < (R:ℝ)⁻¹),
    inv_mul_le_iff₀ (by positivity : (0:ℝ) < R)]
  have m : 4 * |(delta i o x:ℝ)| ≤ R := by
    exact_mod_cast (by omega : (4:ℤ)*|delta i o x| ≤ R)
  unfold coord
  linarith

def around {I : Type} (R : ℕ) (o : Point 3 n) (z : I × Point 3 n) := location R o z.2

theorem location_overlap (I : Type) (p : 0 < R) (n : ℕ) :
    Overlap (around (I := I) (n := n) R) ((2*(R:ℝ)+1)^3) := by
  intro z
  have m : centers (around R) z ⊆ ball (tor n) z.2 R := by
    intro j h
    rw [mem_ball,(world n).symm]
    exact location_close p (mem_filter.mp h).2
  exact_mod_cast (card_le_card m).trans ((world n).ball_card _ _)

theorem location_step (p : 0 < R) (b : 2*(R+2) < side n) (k : (tor n).dist x y ≤ 1)
    (a : closeBy (location R o x) (location R o y)) (i : Fin 3) :
    location R o y i = location R o x i + (R:ℝ)⁻¹ * coord i x y := by
  have w : (tor n).dist o x ≤ R+1 := by
    rcases a with h|h
    · exact (location_close p h).trans (Nat.le_succ _)
    exact (world n).triangle (location_close p h) (by rw [(world n).symm]; exact k)
  unfold side at b
  rw [location,location,coord_add i o x y (by omega),mul_add]

theorem coord_self (x : Point 3 n) (i : Fin 3) : coord i x x = 0 := by
  have t := (delta_data i x x).2
  rw [(tor n).self,abs_le] at t
  rw [coord,show delta i x x = 0 by omega,Int.cast_zero]

theorem coord_exchange (n₀ : 3 ≤ n) (e : Link 3 n) (x : Point 3 n) (i : Fin 3) :
    let y := Equiv.swap (bond e).x (bond e).y x
    (tor n).dist x y ≤ 1 ∧
    coord i x y = GateCharge.signed (bond e) (ind (e.val.2 = i)) x := by
  let u := e.val.2
  have t : move u (bond e).x = (bond e).y := congrArg (fun b => (bond b).y) (recover e)
  have p := move_step u (bond e).x
  have h := move_coord i (bond e).x u
  rw [t] at p h
  dsimp only
  by_cases a : x = (bond e).x
  · rw [a,Equiv.swap_apply_left,GateCharge.signed,ite_eq_left rfl]
    exact ⟨p,h⟩
  by_cases m : x = (bond e).y
  · have l := (world n).symm (bond e).y (bond e).x
    change (tor n).dist (bond e).y (bond e).x = (tor n).dist (bond e).x (bond e).y at l
    rw [GateCharge.signed,ite_eq_right a,ite_eq_left m,m,Equiv.swap_apply_right]
    have d := coord_add i (bond e).x (bond e).y (bond e).x (by omega)
    rw [coord_self,h] at d
    exact ⟨l.trans_le p,by change _ = -ind (u = i);linarith⟩
  rw [Equiv.swap_apply_of_ne_of_ne a m,coord_self,(tor n).self]
  simp [GateCharge.signed,a,m]

abbrev Vertex (n : ℕ) (s : ℝ) (m : ℕ) := Indices 3 n s m × Point 3 n

def moving (z y : Vertex n s m) := ind (z.2 ≠ y.2)

theorem motion (n₀ : 3 ≤ n) (a : Indices 3 n s m → Bool) (z : Vertex n s m)
    (i : Fin 3) :
    let y := (table n s m).circuit.perm a z
    (tor n).dist z.2 y.2 ≤ 1 ∧ coord i z.2 y.2 = chargeAt n s m i z y := by
  obtain ⟨j,x⟩ := z
  let C := (table n s m).circuit
  let y := C.action a j x
  change (tor n).dist x y ≤ 1 ∧ coord i x y = GateCharge.signed (bond j.2.1)
    (if x = y then 0 else MeshLift.direction i j) x
  by_cases h : x = y
  · rw [← h,coord_self,(tor n).self,ite_eq_left rfl]
    simp [GateCharge.signed]
  rw [ite_eq_right h]
  have t : a j = true := by
    by_contra k
    exact h (by simp [y,Circuit.action,k])
  unfold y
  rw [Circuit.action,ite_eq_left t]
  exact coord_exchange n₀ j.2.1 x i

theorem jump_shift (p : 0 < R) (b : 2*(R+2) < side n)
    (a : Indices 3 n s m → Bool) (z : Vertex n s m) (o : Point 3 n) :
    let y := (table n s m).circuit.perm a z
    Shift R (around R o z) (around R o y)
      (fun i => chargeAt n s m i z y) (moving z y) := by
  let y := (table n s m).circuit.perm a z
  have t := motion (by unfold side at b; omega : 3 ≤ n) a z
  have g : (tor n).dist z.2 y.2 ≤ 1 := (t 0).1
  have f (i) : coord i z.2 y.2 = chargeAt n s m i z y := (t i).2
  refine ⟨(ind_mem _).1,fun h => ?_⟩
  by_cases m₀ : z.2 = y.2
  · left
    refine ⟨congrArg (location R o) m₀,funext fun i => ?_⟩
    exact (f i).symm.trans (by rw [m₀,coord_self]; rfl)
  right
  refine ⟨(ind_true m₀).ge,fun i => ?_,fun i => (location_step p b g h i).trans ?_⟩
  · change |chargeAt n s m i z y| ≤ 1
    rw [← f i,coord]
    have d := (delta_data i z.2 y.2).2
    exact_mod_cast (by omega : |delta i z.2 y.2| ≤ (1:ℤ))
  rw [f]
  rfl

end Gap.Harmonic

end PD3
