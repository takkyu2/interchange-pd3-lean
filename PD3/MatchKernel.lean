module

public import PD3.MatchOwed

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

open Tent
variable {h : ℕ}

theorem at_offset (x y : Point 3 n) : atPos (offset x y) x = y := by
  rw [atPos,offset,sub_add_cancel]
  exact ((world n).near (le_refl ((tor n).dist x y))).choose_spec.1

theorem at_close (x : Point 3 n) (e : Close M 0 v) :
    (tor n).dist x (atPos v x) ≤ M := by
  simpa only [at_zero] using at_dist x e

theorem at_exact (x : Point 3 n) (e : Close M 0 v) (b : 2*M < side n) :
    Close ((tor n).dist x (atPos v x)) 0 v := by
  have q := offset_bound x (atPos v x)
  have g := at_inj x ((q.mono (at_close x e)).symm.tri e) (by omega) (at_offset x (atPos v x))
  rwa [g] at q

def vertex0 (n : ℕ) := (world n).proj 0
def pile (M : ℕ) (i : Cube M) :=
  Tent.peak (tor (2*M)) M (vertex0 (2*M)) (atPos i.val (vertex0 (2*M)))

theorem pile_eq (x : Point 3 n) (b : 2*M < side n) (i : Cube M) :
    pile M i = Tent.peak (tor n) M x (atPos i.val x) := by
  have h := in_cube.mp i.property
  have d : 2*M < side (2*M) := by unfold side; omega
  have e := Nat.le_antisymm (at_close (vertex0 (2*M)) (at_exact x h b))
    (at_close x (at_exact (vertex0 (2*M)) h d))
  unfold pile Tent.peak
  rw [e]

theorem pile_sum (x : Point 3 n) (b : 2*M < side n) (f : Point 3 n → ℝ) :
    (∑ i : Cube M, pile M i * f (atPos i.val x)) = ∑ y, Tent.peak (tor n) M x y * f y := by
  let g (i : Cube M) := atPos i.val x
  have j : Set.InjOn g (↑(univ : Finset (Cube M))) := by
    intro i _ m _ h
    exact Subtype.ext (at_inj x ((in_cube.mp i.property).symm.tri (in_cube.mp m.property))
      (by omega) h)
  rw [← sum_subset (subset_univ (univ.image g)) ?_,sum_image j]
  · exact sum_congr rfl fun i _ => by rw [pile_eq x b]
  intro y _ a
  have e : M ≤ (tor n).dist x y := by
    by_contra! t
    exact a (mem_image.mpr ⟨⟨offset x y,in_cube.mpr ((offset_bound x y).mono t.le)⟩,
      mem_univ _,at_offset x y⟩)
  simp [Tent.peak,Nat.sub_eq_zero_of_le e]

def tentLaw (p : 0 < M) : Law (Cube M) where
  mass i := pile M i / Tent.mass M
  nonneg i := div_nonneg (by unfold pile Tent.peak; positivity) (Tent.mass_pos p).le
  norm := by
    let x := vertex0 (2*M)
    have a : 2*M < side (2*M) := by unfold side; omega
    have d := pile_sum x a (fun _ => 1)
    simp only [mul_one,Tent.peak_mass (world (2*M)) x (r := M) (by omega)] at d
    rw [← sum_div,d,div_self (Tent.mass_pos p).ne']

theorem tent_eval (p : 0 < M) (x : Point 3 n) (b : 2*M < side n) (f : Point 3 n → ℝ) :
    (tentLaw p).E (fun i => f (atPos i.val x)) = Tent.convolve (tor n) f M x := by
  simp only [Law.E,tentLaw,div_mul_eq_mul_div,← sum_div,pile_sum x b,Tent.convolve]

abbrev Pad (h : ℕ) := Cube (2^h) × Cube (2^h)
def lens (h : ℕ) : Law (Pad h) :=
  (tentLaw (M := 2^h) (by positivity)).pair (tentLaw (by positivity))

def spanAt (h : ℕ) := 2 * 2^h
def shiftBy (z : Vec) (i : Pad h) := i.2.val + i.1.val + z

theorem shiftBy_close (z : Vec) (i : Pad h) : Close (spanAt h) z (shiftBy z i) := by
  have e := (in_cube.mp i.2.property).translate i.1.val
  rw [zero_add] at e
  have t := ((in_cube.mp i.1.property).tri e).translate z
  rwa [zero_add,← two_mul] at t

theorem lens_eval (x : Point 3 n) (z : Vec) (b : spanAt h < side n) (f : Point 3 n → ℝ) :
    (lens h).E (fun i => f (atPos (shiftBy z i) x)) =
      Tent.convolve (tor n) (Tent.convolve (tor n) f (2^h)) (2^h) (atPos z x) := by
  rw [lens,Law.pair_E,← tent_eval (by positivity) _ b]
  refine Law.congr _ fun i => ?_
  rw [← tent_eval (by positivity) _ b]
  refine Law.congr _ fun j => ?_
  simp only [at_add,shiftBy,add_assoc]

end Panel
end Gap.Sync

end PD3
