module

public import PD3.PriceClear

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

open CurrentBand Canopy Wind Marks
namespace Price
variable {q e h i : ℕ} {β ε δ : ℝ} {w : ℕ → ℝ}
set_option synthInstance.maxSize 1024

theorem far_apart (ρ p : ℝ) (g : 2*(R+M) < side n)
    (i : Fin 3) {j k : ℕ} (lj : j < M) (lk : k < M) (d : 2*R < Nat.dist j k) :
    Detached (rooted (lot n s ρ p m)) (view moveRoot lamps R ∘ path moveRoot i 0 j)
      (view moveRoot lamps R ∘ path moveRoot i 0 k) := by
  intro f
  have b := root_frame (s := s) (m := m) ρ p (by omega : 2*R < side n)
  simp only [comp_apply,path]
  rw [b _ f,b _ f]
  exact (root_pair i ρ p d lj lk g f).trans (_root_.sq _)

theorem root_mix (ρ p : ℝ) (g : 2*(R+M) < side n) (i : Fin 3) (b a : ℝ) :
    Mix (rooted (lot n s ρ p m)) (view moveRoot lamps R) (path moveRoot i 0) (2*R) M b a :=
  exact_mix _ (fun _ => (root_fixed _).1 _) (fun _ j _ k => far_apart ρ p g i j k) b a

variable {r : ℕ → ℕ}

theorem Slow.tag (u : Slow r) (v : Scale w) :
    ∀ᶠ n in atTop, ∀ (s ρ p : ℝ) (m : ℕ) (τ : Root n s m → ℝ),
     Invariant moveRoot τ → (∀ x, |τ x| ≤ 1) → (rooted (lot n s ρ p m)).E τ = 0 →
       norm₁ (rooted (lot n s ρ p m)) (avg (rooted (lot n s ρ p m))
         (view moveRoot lamps (r n)) τ) ≤ 1 / w n := by
  let u₀ := ((constant 2).mul ((constant 2).mul u)).add (constant 1)
  let v₀ : Scale (fun n => 4*w n^4) := ⟨(slow_const _).mul (v.1.pow 4),
    v.2.mono fun _ h => one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)⟩
  obtain ⟨L,e,h,a⟩ := ((scale_abs u₀).mul v₀).choose
  filter_upwards [v.2,h.eventually (eventually_gt_atTop 0),a,
    ((constant 2).mul (u.add e) : Slow _).lt_side] with n j y g k
  have t := (le_abs_self _).trans_lt k
  unfold sideR at t
  have b : 2*(r n+L n) < side n := by exact_mod_cast t
  intro s ρ p m τ ht h₁ h₀
  have p₀ : 0 < w n := by linarith
  refine tag_segment _ (u := path moveRoot 0 0) (fun _ => (root_fixed _).1 _)
    (fun _ _ => ht _ _) h₁ h₀ (by positivity) y
    (root_mix (R := r n) ρ p b 0 1 _) ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at g
  push_cast at g ⊢
  field_simp
  nlinarith [show 0 ≤ w n^4 by positivity]

variable {Ω E : Type} [Fintype Ω] {F : Ω → E} {f τ : Ω → ℝ} {ok : Ω → Prop} {c : ℝ}

omit [Fintype Ω] in
theorem recover (u : ∀ x, |f x| ≤ c) (hc : 0 ≤ c)
    (v : ∀ x y, ok x → ok y → F x = F y → f x = f y) :
    ∃ g : Ω → ℝ, Refines F g ∧ (∀ x, |g x| ≤ c) ∧ ∀ x, ok x → g x = f x := by
  let G (a : E) := if y : ∃ x, ok x ∧ F x = a then f y.choose else 0
  refine ⟨G ∘ F,fun _ _ h => congrArg G h,fun x => ?_,fun x z => ?_⟩
  · simp only [comp_apply,G]
    split
    · exact u _
    rwa [abs_zero]
  have b : ∃ y, ok y ∧ F y = F x := ⟨x,z,rfl⟩
  simp only [comp_apply,G,dite_eq_left b]
  exact v _ _ b.choose_spec.1 z b.choose_spec.2

theorem price_tag (P : Law Ω) (u : ∀ x, |f x| ≤ c) (hc : 0 ≤ c)
    (v : ∀ x y, ok x → ok y → F x = F y → f x = f y)
    (e : P.prob (fun x => ¬ok x) ≤ ε) (t : ∀ x, |τ x| ≤ 1)
    (r : norm₁ P (avg P F τ) ≤ ε) :
    |P.E (fun x => τ x * f x)| ≤ 3*c*ε := by
  obtain ⟨g,l,b,h⟩ := recover u hc v
  have a : |P.E (fun x => g x*τ x)| ≤ c*ε := by
    rw [← pull P l]
    refine (exp_abs _ _).trans ((P.mono (g := fun x => c*|avg P F τ x|) ?_).trans ?_)
    · intro x
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (b x) (abs_nonneg _)
    rw [Law.const_mul]
    exact mul_le_mul_of_nonneg_left r hc
  have d : |P.E (fun x => τ x * f x) - P.E (fun x => g x*τ x)| ≤ (2*c)*ε := by
    rw [← Law.sub]
    refine (exp_abs _ _).trans ((P.mono (g := fun x => (2*c)*ind (¬ok x)) ?_).trans ?_)
    · intro x
      rw [mul_comm (g x),← mul_sub,abs_mul]
      by_cases z : ok x
      · simp [h x z,ind_false (not_not.mpr z)]
      rw [ind_true z,mul_one,two_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (t x)).trans
        ((abs_sub ..).trans (add_le_add (u x) (b x)))
    rw [Law.const_mul]
    exact mul_le_mul_of_nonneg_left e (by positivity)
  have q := abs_sub_le (P.E (fun x => τ x * f x)) (P.E (fun x => g x*τ x)) 0
  simp only [sub_zero] at q
  linarith only [q,a,d]

end Price
end Gap.Sync

end PD3
