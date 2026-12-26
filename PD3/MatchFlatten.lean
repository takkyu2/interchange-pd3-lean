module

public import PD3.MatchSelect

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

def flatten (a b x : ℝ) := max (x - |a-b|) (min x (min a b))

theorem flat_pin (a b : ℝ) : flatten a b a = flatten a b b := by
  unfold flatten
  rcases le_total a b with h|h
  · rw [min_eq_left h,abs_of_nonpos (by linarith),min_self,min_eq_right h,
      max_eq_right (by linarith),max_eq_right (by linarith)]
  rw [min_eq_right h,abs_of_nonneg (by linarith),min_self,min_eq_right h,
    max_eq_right (by linarith),max_eq_right (by linarith)]

theorem flat_bounds (a b x : ℝ) : x - |a-b| ≤ flatten a b x ∧ flatten a b x ≤ x :=
  ⟨le_max_left _ _,max_le (sub_le_self _ (abs_nonneg _)) (min_le_left ..)⟩

theorem flat_mono (a b x y : ℝ) (h : x ≤ y) :
    flatten a b x ≤ flatten a b y ∧ flatten a b y ≤ flatten a b x + (y-x) := by
  refine ⟨max_le_max (by linarith) (min_le_min h le_rfl),?_⟩
  unfold flatten
  rw [← max_add_add_right, ← min_add_add_right]
  apply max_le_max (by linarith)
  exact min_le_min (by linarith) (by linarith)

theorem flat_contract (a b x y : ℝ) :
    |flatten a b x - flatten a b y| ≤ |x-y| := by
  rcases le_total x y with h|h
  · obtain ⟨e,f⟩ := flat_mono a b x y h
    rw [abs_of_nonpos (sub_nonpos.mpr e),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  obtain ⟨e,f⟩ := flat_mono a b y x h
  rw [abs_of_nonneg (sub_nonneg.mpr e),abs_of_nonneg (sub_nonneg.mpr h)]
  linarith

/-- Simultaneously identify a finite set of pairs of potential values.
The distortion of any difference is at most the total length contracted. -/
theorem flatten_sum {I : Type} (l r : I → ℝ) (U : Finset I) :
    ∃ f : ℝ → ℝ, (∀ i ∈ U, f (l i) = f (r i)) ∧
      (∀ x y, |f x - f y| ≤ |x-y|) ∧
      ∀ x, x - (∑ i ∈ U, |l i - r i|) ≤ f x ∧ f x ≤ x := by
  induction U using Finset.induction_on with
  | empty => exact ⟨id,by simp,fun _ _ => le_rfl,by simp⟩
  | @insert i U hi ih =>
    obtain ⟨f,b,h,v⟩ := ih
    refine ⟨flatten (f (l i)) (f (r i)) ∘ f,?_,
      fun x y => (flat_contract _ _ _ _).trans (h x y),?_⟩
    · intro j w
      rcases mem_insert.mp w with rfl|w
      · exact flat_pin ..
      exact congrArg (flatten (f (l i)) (f (r i))) (b j w)
    intro x
    rw [sum_insert hi]
    have e := flat_bounds (f (l i)) (f (r i)) (f x)
    exact ⟨le_trans (by linarith only [(v x).1,h (l i) (r i)]) e.1,e.2.trans (v x).2⟩

theorem identify {I : Type} (l r : I → ℝ) (U : Finset I) (x y : ℝ)
    (h : ∀ f : ℝ → ℝ, (∀ i ∈ U, f (l i) = f (r i)) → f x = f y) :
    |x-y| ≤ ∑ i ∈ U, |l i - r i| := by
  obtain ⟨f,b,_,v⟩ := flatten_sum l r U
  rw [abs_le]
  constructor <;> linarith only [h f b,(v x).1,(v x).2,(v y).1,(v y).2]

end Panel
end Gap.Sync

end PD3
