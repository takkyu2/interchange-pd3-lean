module

public import PD3.PathSpans

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks Marks Stein Equiv
variable {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Perm I} {S : Finset I}
  {D j k : ℕ} {u v : unitInterval} {i : I} {a : Fin k → I}
  {d : Fin 3} {b : I → R3} {ε K : ℝ}

variable {f g : Track k} {L : ℝ} {F : Reader k}

def variationSet (D : ℕ) (f : Track k) : Set ℝ :=
  {y | y = 0 ∨ ∃ (i : Fin k) (u v : unitInterval) (d : Fin 3),
    |(u:ℝ) - v| ≤ 1/(D:ℝ) ∧ y = min 1 |f i u d - f i v d|}

def wobble (D : ℕ) : Reader k := fun _ f => sSup (variationSet D f)

theorem variation_zero (D : ℕ) (f : Track k) : 0 ∈ variationSet D f := Or.inl rfl

theorem variation_one (D : ℕ) (f : Track k) : 1 ∈ upperBounds (variationSet D f) := by
  rintro y (rfl|⟨i,u,v,d,h,rfl⟩)
  · exact zero_le_one
  exact min_le_left ..

theorem wobble_nn (D : ℕ) (x : Fin k → ℝ) (f : Track k) : 0 ≤ wobble D x f :=
  le_csSup ⟨_,variation_one D f⟩ (variation_zero D f)

theorem wobble_light : Light (wobble (k := k) D) := by
  intro x f
  rw [abs_of_nonneg (wobble_nn ..)]
  exact csSup_le ⟨_,variation_zero D f⟩ (variation_one D f)

theorem wobble_le (x : Fin k → ℝ) (p : 0 ≤ ε)
    (q : ∀ i (u v : unitInterval) d, |(u:ℝ) - (v:ℝ)| ≤ 1/(D:ℝ) → min 1 |f i u d - f i v d| ≤ ε) :
    wobble D x f ≤ ε := by
  refine csSup_le ⟨_,variation_zero D f⟩ ?_
  rintro y (rfl|⟨i,u,v,d,h,rfl⟩)
  · exact p
  exact q i u v d h

theorem wobble_at (x : Fin k → ℝ) (i : Fin k) (d : Fin 3)
    (h : |(u:ℝ) - v| ≤ 1/(D:ℝ)) :
    min 1 |f i u d - f i v d| ≤ wobble D x f :=
  le_csSup ⟨_,variation_one D f⟩ (Or.inr ⟨i,u,v,d,h,rfl⟩)

theorem wobble_add (x y : Fin k → ℝ) (p : 0 ≤ ε) (h : ∀ i u d, |f i u d - g i u d| ≤ ε) :
    wobble D x f ≤ wobble D y g + 2*ε := by
  refine wobble_le x (add_nonneg (wobble_nn ..) (by positivity)) ?_
  intro i u v d w
  rw [add_comm,← sub_le_iff_le_add]
  refine (sub_le_sub le_rfl (wobble_at (f := g) y i d w)).trans
    ((le_abs_self _).trans ((abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)))
  · rw [sub_self,abs_zero]; positivity
  refine (abs_abs_sub_abs_le_abs_sub ..).trans ?_
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub ..).trans (add_le_add (h i u d) (h i v d))

theorem wobble_stable : Stable (wobble (k := k) D) 2 := by
  intro x y f g ε p _ h
  rw [abs_le,neg_le,neg_sub,sub_le_iff_le_add,sub_le_iff_le_add]
  exact ⟨by rw [add_comm]; exact wobble_add y x p (fun i u d =>
    (abs_sub_comm ..).trans_le (h i u d)),by rw [add_comm]; exact wobble_add x y p h⟩

theorem read_lip (h : Stable F L) (p : 0 ≤ L) :
    LipschitzWith ⟨L,p⟩ (read F) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  have a (i : Fin k) := dist_le_pi_dist x y i
  simp only [Prod.dist_eq,max_le_iff] at a
  refine h _ _ _ _ _ dist_nonneg (fun i => ?_) (fun i u d => ?_)
  · rw [← Real.dist_eq]; exact (a i).1
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist _ _ d).trans ((ContinuousMap.dist_apply_le_dist u).trans (a i).2)

end ArcRoot

end PD3
