module

public import PD3.PriceTag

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

def spatial (f : Root n s m → ℝ) (o : draw n s m) := (∑ y, f (o,y)) / V n

theorem spatial_eq (f : Root n s m → ℝ) (o : draw n s m) :
    spatial f o = (uniform (Point 3 n)).E (fun y => f (o,y)) := by
  rw [spatial,uniform_E,vol_eq]

variable {r : ℕ → ℕ} {c : ℕ → ℝ}

def Reads (A : Setup) (l : List (Indices 3 n s m)) (R : ℕ) (f : Root n s m → ℝ) :=
  ∀ D H, Room D R H n n → ∀ x y, Sound A l D R x → Sound A l D R y →
    See H x y → f x = f y

theorem Precise.spatial (g : Precise s) (hs : 0 < s) (hp : 0 < A.p) (z : A.p ≤ 1)
    (u : Slow r) (v : Scale w) (b : Scale c) (β : ℝ) :
    ∃ Q, ∀ᶠ n in atTop, ∀ ρ, Region 1 Q n ρ → ∀ᶠ m in atTop,
      ∀ l : List (Indices 3 n s m), Funded A β ρ l → ∀ f : Root n s m → ℝ,
      Reads A l (r n) f → (∀ x, |f x| ≤ c n) →
        (lot n s ρ A.p m).E (fun o => |spatial f o - (lot n s ρ A.p m).E (spatial f)|) ≤ 1/w n := by
  let y := ((scale_const (by norm_num : (1:ℝ) ≤ 6)).mul b).mul v
  obtain ⟨Q,D,H,a,t⟩ := g.sound (β := β) hs hp z u y
  refine ⟨Q,?_⟩
  filter_upwards [v.2,b.2,t,a.tag y] with n hw hc j q
  intro ρ e
  filter_upwards [j.2.2.2 ρ e] with m k l B f h x
  let μ := lot n s ρ A.p m
  have cp : 0 < c n := zero_lt_one.trans_le hc
  have wp : 0 < w n := zero_lt_one.trans_le hw
  refine (Panel.test_bound μ _ (a := 3*c n*(1/(6*c n*w n))) ?_ _).trans ?_
  · intro τ hτ h₀
    have q₀ := q s ρ A.p m (fun x => τ x.1) (fun _ _ => rfl) (fun _ => hτ _)
      (by simp only [rooted,Law.pair_E,Law.const]; exact h₀)
    have a₀ := price_tag _ x cp.le
      (h (D n) (H n) ⟨j.1,j.2.1,j.2.2.1,j.2.2.1⟩)
      (k l B) (fun _ => hτ _) q₀
    simp only [rooted,Law.pair_E,Law.const_mul] at a₀
    simp only [spatial_eq]
    exact a₀
  rw [sub_self,abs_zero,add_zero]
  exact le_of_eq (by field_simp;norm_num)

end Price
end Gap.Sync

end PD3
