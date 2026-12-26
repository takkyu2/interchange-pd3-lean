module

public import PD3.PoolSelect
public import PD3.PortFee

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Pool

open Toth34.Route Toth34.Grid Toth34.Slots Conduct MeshLift Current.Resol
set_option synthInstance.maxSize 512
variable {s p q ρ : ℝ} {n m R M N : ℕ} {u v z : Vec} {x y : Point 3 n}

def atPos (z : Vec) (x : Point 3 n) : Point 3 n := (world n).proj (z + x.val)

theorem at_zero (x : Point 3 n) : atPos 0 x = x := by
  rw [atPos,zero_add]; exact canonical_project x

theorem at_add (u v : Vec) (x : Point 3 n) : atPos u (atPos v x) = atPos (u+v) x := by
  unfold atPos
  rw [add_assoc]
  apply Grid.same.mpr
  intro i
  simp only [Pi.add_apply]
  exact (Grid.residue n (v i + x.val i)).add_left _

theorem at_inj (x : Point 3 n) (h : Close M u v) (b : M < side n)
    (e : atPos u x = atPos v x) : u = v :=
  add_right_cancel ((world n).short b (h.translate x.val) e)

theorem at_bij (n : ℕ) (u : Vec) : Bijective (atPos (n := n) u) := by
  refine (Finite.injective_iff_bijective).mp ?_
  exact LeftInverse.injective (g := atPos (-u)) (fun x => by rw [at_add,neg_add_cancel,at_zero])

theorem at_dist (x : Point 3 n) (e : Close R u v) :
    (tor n).dist (atPos u x) (atPos v x) ≤ R :=
  (world n).project (e.translate x.val)

abbrev Root (n : ℕ) (s : ℝ) (m : ℕ) := draw n s m × Point 3 n

def moveRoot (u : Vec) (x : Root n s m) : Root n s m := (x.1,atPos u x.2)

def rooted (P : Law (draw n s m)) := P.pair (uniform (Point 3 n))

theorem root_fixed (P : Law (draw n s m)) :
    Stationary (rooted P) moveRoot := by
  refine ⟨fun u f => ?_,fun x => by simp [moveRoot,at_zero],
    fun u v x => by simp [moveRoot,at_add]⟩
  rw [rooted,Law.pair_E,Law.pair_E]
  refine P.congr fun x => ?_
  rw [uniform_E,uniform_E]
  exact congrArg (· / vol _) (Equiv.sum_comp (Equiv.ofBijective _ (at_bij n u))
    (fun y => f (x,y)))

abbrev Button (s : ℝ) (m : ℕ) := LayerIndex s × Fin 3 × Fin (m+1)
abbrev Lamps (s : ℝ) (m : ℕ) := Environment (Button s m)

def pinAt (x : Point 3 n) (i : Button s m) : Indices 3 n s m :=
  (i.1,outgoing x i.2.1,i.2.2)

def lamps (x : Root n s m) : Lamps s m := read (pinAt x.2) x.1.2

abbrev Board (R : ℕ) (s : ℝ) (m : ℕ) := Cube R → Lamps s m

def indexAt (x : Point 3 n) (z : Vec) (j : Cube R × Button s m) :=
  pinAt (atPos (j.1.val + z) x) j.2

def unpack (u : Environment (Cube R × Button s m)) : Board R s m :=
  fun y => read (Prod.mk y) u

theorem pin_eq {i j : Button s m} (e : pinAt x i = pinAt y j) : x = y ∧ i = j := by
  have f := Prod.mk.inj e
  have k := Prod.mk.inj f.2
  have w := Prod.mk.inj (congrArg Subtype.val k.1)
  exact ⟨Subtype.ext w.1,Prod.ext f.1 (Prod.ext w.2 k.2)⟩

theorem index_inj (x : Point 3 n) (z : Vec) (g : 2*R < side n) :
    Injective (indexAt (R := R) (s := s) (m := m) x z) := by
  intro a b e
  obtain ⟨w,l⟩ := pin_eq e
  have k := ((in_cube.mp a.1.property).symm.tri (in_cube.mp b.1.property)).translate z
  exact Prod.ext (Subtype.ext (add_right_cancel (at_inj x k (by omega) w))) l

theorem view_read (o : draw n s m) (x : Point 3 n) (R : ℕ) (z : Vec) :
    view moveRoot lamps R (moveRoot z (o,x)) = unpack (read (indexAt x z) o.2) := by
  funext y
  simp only [view,moveRoot,lamps,at_add]
  rfl

theorem index_avoid {j k : ℕ} (i : Fin 3) (x : Point 3 n)
    (h : 2*R < Nat.dist j k) (lj : j < M) (lk : k < M) (l : 2*(R+M) < side n)
    (a b : Cube R × Button s m) :
    indexAt x (stride i j + 0) a ≠ indexAt x (stride i k + 0) b := by
  intro e
  have w := (pin_eq e).1
  have t (a : Cube R) (j : ℕ) (g : j < M) :
      Close (R+M) 0 (a.val + (stride i j + 0)) := by
    rw [add_zero]
    have m := (in_cube.mp a.property).translate (stride i j)
    rw [zero_add] at m
    exact (stride_small i j).extend m (by omega)
  exact line_apart 0 i h (in_cube.mp a.1.property) (in_cube.mp b.1.property)
    (at_inj x ((t _ _ lj).symm.tri (t _ _ lk)) (by omega) w)

def frame (R : ℕ) (s p : ℝ) (m : ℕ) : Law (Board R s m) :=
  (ensemble _ (chance s m) p).image unpack

theorem root_eval {d : ℝ} (ρ : ℝ) (f : Root n s m → ℝ)
    (g : Environment (Indices 3 n s m) → Point 3 n → ℝ)
    (h : ∀ o x, f (o,x) = g o.2 x)
    (k : ∀ x, (ensemble _ (chance s m) p).E (fun u => g u x) = d) :
    (rooted (lot n s ρ p m)).E f = d := by
  rw [rooted,Law.pair_E,Law.swap]
  refine Eq.trans ?_ ((uniform (Point 3 n)).const d)
  refine Law.congr _ fun x => ?_
  rw [lot,experiment,Law.pair_E]
  simp only [h,Law.const]
  exact k x

theorem root_frame (ρ p : ℝ) (h : 2*R < side n) (z : Vec) (f : Board R s m → ℝ) :
    (rooted (lot n s ρ p m)).E
        (fun y => f (view moveRoot lamps R (moveRoot z y))) =
      (frame R s p m).E f := by
  apply root_eval ρ _ (fun a x => f (unpack (read (indexAt x z) a)))
  · intro o x
    rw [view_read]
  intro x
  rw [frame,Law.image_E]
  exact read_law (index_inj x z h) _ _ (f ∘ unpack)

theorem root_pair {j k : ℕ} (i : Fin 3) (ρ p : ℝ)
    (h : 2*R < Nat.dist j k) (lj : j < M) (lk : k < M) (l : 2*(R+M) < side n)
    (f : Board R s m → ℝ) :
    (rooted (lot n s ρ p m)).E (fun y =>
        f (view moveRoot lamps R (path moveRoot i 0 j y)) *
        f (view moveRoot lamps R (path moveRoot i 0 k y))) =
      ((frame R s p m).E f)^2 := by
  apply root_eval ρ _ (fun a x =>
    f (unpack (read (indexAt x (stride i j + 0)) a)) *
    f (unpack (read (indexAt x (stride i k + 0)) a)))
  · intro o x
    rw [path,path,view_read,view_read]
  intro x
  rw [frame,Law.image_E,pow_two]
  have g : 2*R < side n := by omega
  exact read_pair (index_inj x _ g) (index_inj x _ g) (index_avoid i x h lj lk l)
    _ _ (f ∘ unpack) (f ∘ unpack)

end Gap.Pool

end PD3
