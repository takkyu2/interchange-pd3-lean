module

public import PD3.PoolRoot
public import PD3.PoolHalf

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Pool

open Toth34.Route Toth34.Grid Toth34.Slots Conduct MeshLift Current.Resol
set_option synthInstance.maxSize 512
variable {s p q ρ σ : ℝ} {n l m R M N : ℕ} {u v z : Vec} {x y : Point 3 n}

abbrev Both (n l : ℕ) (s : ℝ) (m : ℕ) := Root n s m ⊕ Root l s m

def pooled (n l : ℕ) (s ρ σ p : ℝ) (m : ℕ) :=
  half (rooted (lot n s ρ p m)) (rooted (lot l s σ p m))

def walk : Vec → Both n l s m → Both n l s m := pairShift moveRoot moveRoot
def rawAt : Both n l s m → Lamps s m := Sum.elim lamps lamps

theorem walk_preserves :
    Stationary (pooled n l s ρ σ p m) walk := pair_fixed _ _ (root_fixed _) (root_fixed _)

theorem pooled_frame (ρ σ p : ℝ) (g : 2*R < side n) (h : 2*R < side l)
    (z : Vec) (f : Board R s m → ℝ) :
    (pooled n l s ρ σ p m).E (fun y => f (view walk rawAt R (walk z y))) =
      (frame R s p m).E f := by
  rw [pooled,half_E]
  exact (congrArg (· / 2) (congrArg₂ (·+·) (root_frame ρ p g z f)
    (root_frame σ p h z f))).trans (by ring)

theorem same_windows (ρ σ p : ℝ) (g : 2*R < side n) (h : 2*R < side l) :
    Unbiased (pooled n l s ρ σ p m) sign (view walk rawAt R) := by
  intro f
  rw [pooled,half_signed _ _ (fun x => f (view walk rawAt R x))]
  have e := root_frame ρ p g 0 f
  have d := root_frame σ p h 0 f
  simp only [(root_fixed (lot n s ρ p m)).2.1] at e
  simp only [(root_fixed (lot l s σ p m)).2.1] at d
  exact (congrArg (· / 2) (congrArg₂ (· - ·) e d)).trans (by ring)

theorem independent_windows (ρ σ p : ℝ) (g : 2*(R+M) < side n) (h : 2*(R+M) < side l)
    (i : Fin 3) {j k : ℕ} (lj : j < M) (lk : k < M) (d : 2*R < Nat.dist j k) :
    Detached (pooled n l s ρ σ p m) (view walk rawAt R ∘ path walk i 0 j)
      (view walk rawAt R ∘ path walk i 0 k) := by
  intro f
  have b := pooled_frame (s := s) (m := m) ρ σ p (by omega : 2*R < side n) (by omega : 2*R < side l)
  simp only [comp_apply,path]
  rw [b _ f,b _ f,pooled,half_E]
  exact (congrArg (· / 2) (congrArg₂ (·+·)
    (root_pair i ρ p d lj lk g f) (root_pair i σ p d lj lk h f))).trans (by ring)

theorem window_mix (ρ σ p : ℝ) (g : 2*(R+M) < side n) (h : 2*(R+M) < side l)
    (i : Fin 3) (b a : ℝ) :
    Mix (pooled n l s ρ σ p m) (view walk rawAt R) (path walk i 0) (2*R) M b a :=
  exact_mix _ (fun _ => walk_preserves.1 _) (fun _ j _ k => independent_windows ρ σ p g h i j k)
    b a

variable {a b : ℝ} {K : ℕ}
open Harmonic (clip)

theorem paired_flat (ρ σ p : ℝ) (U H R : ℕ → ℕ)
    (w : ∀ j < K, 2*(U j+R j) < side n ∧ 2*(U j+R j) < side l)
    (h : ∀ j < K, U j ≤ U (j+1)) (v : ∀ j < K, H j + 2*R j ≤ U (j+1))
    (f : Both n l s m → ℝ) (hb : 0 ≤ b)
    (e : ∀ i, norm₁ (pooled n l s ρ σ p m) (slope walk f i - clip b ∘ slope walk f i) ≤ a)
    (ha : 0 ≤ a)
    (r : ∀ j < K, (2*((2*U j:ℕ):ℝ)+1)*b^2 ≤ (R j)*a^2)
    (y : 6*b^2 < K*a^2) :
    ∃ j < K, ∀ z, Close (R j) 0 z →
      norm₁ (pooled n l s ρ σ p m) (Pool.cov (pooled n l s ρ σ p m)
        (view walk rawAt (H j)) sign (fun x => f (walk z x) - f x)) ≤ 24*(R j)*a :=
  flat_level _ walk_preserves (fun j => view walk rawAt (U j))
    (fun j => view walk rawAt (H j)) R (fun j => 2*U j)
    (fun j k i => window_mix ρ σ p (w j k).1 (w j k).2 i b a)
    (fun j k => enlarge _ _ (h j k))
    (fun j k => translate_view _ (walk_preserves (ρ := ρ) (σ := σ) (p := p)) _ (v j k)) f hb e ha r
    (sign_fixed moveRoot moveRoot) (fun x _ => sign_abs x) y

end Gap.Pool

end PD3
