module

public import PD3.PoolWalk

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Pool

open Toth34 Toth34.Readers
variable {Ω A B C : Type} [Fintype Ω] (P : Law Ω) {F : Ω → A} {G : Ω → B}
  {H : Ω → C} {f g : Ω → ℝ} {x y : Ω} {a b t : ℝ}

open Toth34.Grid
open Harmonic (clip)
variable {T : Vec → Ω → Ω} {M N R : ℕ} {u v z : Vec} {τ : Ω → ℝ}

def tilted (τ f : Ω → ℝ) (m : Bool) (x : Ω) := if m then τ x * f x else f x
def mark (T : Vec → Ω → Ω) (τ f : Ω → ℝ) (b : ℝ) (i : Bool × Fin 3) :=
  clip b ∘ slope T (tilted τ f i.1) i.2

theorem tilt_tail (t : Invariant T τ) (h : ∀ x, 0 < P.mass x → |τ x| ≤ 1)
    (hb : 0 ≤ b) (f : Ω → ℝ) (d : Fin 3) (m : Bool) :
    norm₁ P (slope T (tilted τ f m) d - clip b ∘ slope T (tilted τ f m) d) ≤
      norm₁ P (slope T f d - clip b ∘ slope T f d) := by
  rw [clip_loss P hb,clip_loss P hb]
  refine P.mono_on fun x e => max_le_max le_rfl (sub_le_sub ?_ le_rfl)
  cases m
  · exact le_rfl
  change |slope T (fun y => τ y*f y) d x| ≤ _
  rw [sign_slope t,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h x e)

theorem conditional_flat (t : Stationary P T) (w : ∀ i, Mix P F (path T i 0) M R b a)
    (h : Refines G F) (j : RefinesBox T G H (2*R)) (f : Ω → ℝ) (hb : 0 ≤ b)
    (e : ∀ i, norm₁ P (slope T f i - clip b ∘ slope T f i) ≤ a) (ha : 0 ≤ a)
    (r : (2*(M:ℝ)+1)*b^2 ≤ R*a^2)
    (v : Invariant T τ) (u : ∀ x, 0 < P.mass x → |τ x| ≤ 1)
    (m : ∀ i, score P G (mark T τ f b i) - score P F (mark T τ f b i) ≤ a^2)
    (q : Close R 0 z) :
    norm₁ P (cov P H τ (fun x => f (T z x) - f x)) ≤ 24*R*a := by
  have y (l : Bool) := flat P t w h j (tilted τ f l) hb
    (fun i => (tilt_tail P v u hb f i l).trans (e i)) ha r (fun i => m (l,i)) q
  refine (cov_norm P H u _).trans ?_
  have b₀ := y false
  have b₁ := y true
  simp only [tilted,↓reduceIte,v z,← mul_sub] at b₀ b₁
  exact (add_le_add b₁ b₀).trans_eq (by ring)

/-- Six observables suffice for the two sample classes and all axes.
The radii and observation types can depend on the level. -/
theorem flat_level {K : ℕ} {L D : ℕ → Type} (t : Stationary P T)
    (F : ∀ i, Ω → L i) (H : ∀ i, Ω → D i) (R M : ℕ → ℕ)
    (w : ∀ j < K, ∀ i, Mix P (F j) (path T i 0) (M j) (R j) b a)
    (h : ∀ j < K, Refines (F (j+1)) (F j))
    (l : ∀ j < K, RefinesBox T (F (j+1)) (H j) (2*R j))
    (f : Ω → ℝ) (hb : 0 ≤ b)
    (e : ∀ i, norm₁ P (slope T f i - clip b ∘ slope T f i) ≤ a) (ha : 0 ≤ a)
    (r : ∀ j < K, (2*(M j:ℝ)+1)*b^2 ≤ (R j)*a^2)
    (v : Invariant T τ) (u : ∀ x, 0 < P.mass x → |τ x| ≤ 1)
    (y : 6*b^2 < K*a^2) :
    ∃ j < K, ∀ z, Close (R j) 0 z →
      norm₁ P (cov P (H j) τ (fun x => f (T z x) - f x)) ≤ 24*(R j)*a := by
  obtain ⟨j,hj,q⟩ := select_level P F h (mark T τ f b)
    (fun _ _ _ => Harmonic.clip_range hb _) (a := a) (by norm_num;exact y)
  exact ⟨j,hj,fun _ d => conditional_flat P t (w j hj) (h j hj) (l j hj) f hb e ha
    (r j hj) v u q d⟩

end Gap.Pool

end PD3
