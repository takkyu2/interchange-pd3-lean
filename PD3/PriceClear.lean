module

public import PD3.PricePrediction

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

variable {r : ℕ → ℕ}

theorem divide_budget {a b c : ℝ} (p : 0 < a) (v : 0 < b) (q : 0 ≤ c) :
    a * (c * (1 / (b * a * (|c|+1)))) ≤ 1/b := by
  rw [abs_of_nonneg q,mul_one_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) v]
  linarith only [mul_pos p v]

theorem Precise.clear (g : Precise s) (hs : 0 < s) (hp : 0 < p) (z : p ≤ 1)
    (u : Slow r) (v : Scale w) :
    ∃ (Q : ℕ) (D : ℕ → Depth), Slow (fun n => (D n).span (r n) + (D n).step+1) ∧
      ∀ᶠ n in atTop, ∀ ρ, Region 1 Q n ρ → ∀ᶠ m in atTop,
        (rooted (lot n s ρ p m)).prob (fun x => ¬Clear (D n) (r n) x) ≤ 1/w n := by
  let y := (scale_const (by norm_num : (1:ℝ) ≤ 4)).mul v
  obtain ⟨B,b,h⟩ := (y.mul u.count).local_bound_at hs hp z
  have j := (u.add b).count
  obtain ⟨Q,M,c,l⟩ := g p hp z _ (y.mul j)
  obtain ⟨K,k,x⟩ := ((y.mul j).mul (scale_abs c)).local_bound_at hs hp z
  refine ⟨Q,fun n => ⟨B n,M n,K n⟩,?_,?_⟩
  · exact ((((u.add b).add (c.mul k)).add (constant 2)).add k).add (constant 1)
  filter_upwards [h,l,x,v.2] with n f e m t
  intro ρ a
  have d : 0 < w n := zero_lt_one.trans_le t
  filter_upwards [serial_box hs hp (by positivity : 0 < 1/(4*w n)) n ρ,
    f ρ,e ρ a,m ρ] with m b₀ c₀ y₀ z₀
  have v₀ := neighbors_bound _ (r n) _ c₀
  have v₁ := neighbors_bound _ (r n+B n) _ y₀
  have v₂ := neighbors_bound _ (r n+B n) _ (loops_bound _ (M n) z₀)
  have j₀ := count_pos (r n)
  have j₁ := count_pos (r n+B n)
  have a₀ : Sync.count (r n) * (1 / (4*w n * Sync.count (r n))) = 1/(4*w n) := by
    field_simp
  have a₁ : Sync.count (r n+B n) * (1 / (4*w n * Sync.count (r n+B n))) = 1/(4*w n) := by
    field_simp
  have a₂ := divide_budget j₁ (by positivity : 0 < 4*w n) (Nat.cast_nonneg (α := ℝ) (M n))
  exact (and_bound _ b₀ (and_bound _ (v₀.trans_eq a₀)
    (and_bound _ (v₁.trans_eq a₁) (v₂.trans a₂)))).trans_eq (by ring)

theorem Precise.sound (g : Precise s) (hs : 0 < s) (hp : 0 < A.p) (z : A.p ≤ 1)
    (u : Slow r) (v : Scale w) :
    ∃ (Q : ℕ) (D : ℕ → Depth) (H : ℕ → ℕ), Slow H ∧
      ∀ᶠ n in atTop, (D n).span (r n) ≤ H n ∧ (D n).step+1 ≤ H n ∧ 2*H n < side n ∧
        ∀ ρ, Region 1 Q n ρ → ∀ᶠ m in atTop, ∀ l : List (Indices 3 n s m), Funded A β ρ l →
          (rooted (lot n s ρ A.p m)).prob (fun x => ¬Sound A l (D n) (r n) x) ≤ 1/w n := by
  have a := (scale_const (by norm_num : (1:ℝ) ≤ 3)).mul v
  obtain ⟨Q,D,b,c⟩ := g.clear hs hp z u a
  let H n := (D n).span (r n) + (D n).step+1
  refine ⟨Q,D,H,b,?_⟩
  filter_upwards [c,((constant 2).mul b : Slow _).lt_side,
    (a.mul u.count).feasible (q := Q),missed_rapid A.B A.r 1,a.1.lt_side,v.2]
    with n f t h y k p
  refine ⟨by unfold H;omega,by unfold H;omega,?_,?_⟩
  · have z := (le_abs_self _).trans_lt t
    unfold sideR at z
    exact_mod_cast z
  intro ρ v₀
  filter_upwards [f ρ v₀] with m w₀ l d
  have p₁ : 0 < 3*w n := by linarith
  have z₁ : missed A.B A.r n ≤ 1/(3*w n) := by
    rw [pow_one] at y
    refine (le_abs_self _).trans ((le_div_iff₀ p₁).mpr
      ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans k.le) (abs_nonneg _)).trans y))
  have z₂ : Sync.count (r n) * ρ ≤ 1/(3*w n) := by
    rw [le_div_iff₀ p₁]
    exact le_trans (by apply le_of_eq; ring) (h _ v₀).le
  exact (sound_bound d v₀.1 _ w₀).trans
    ((add_le_add z₁ (add_le_add le_rfl z₂)).trans_eq (by ring))

end Price
end Gap.Sync

end PD3
