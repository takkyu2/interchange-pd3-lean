module

public import PD3.SlowPower

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Grid Gap Gap.Canopy Pulse
namespace MarkedCurrent

variable {B W J n m r k : ℕ} {s d t a : ℝ}

theorem first_price {t : ℕ} {ε : ℝ} (h : Exchange (spatialLaw s n) r ε) (hs : 0 < s)
    (u : t ≤ r) (a₀ : 1 ≤ a) (b : 2*a < side n) (c : (t:ℝ)*a < side n)
    (k : ℕ) (x : V n ≤ a^k) (l : aggregate s n r t ε ≤ 230/a^6)
    (y : 230+5*(2+(k+4)).factorial*expBound s ≤ a) :
    (∫ ω, Phi s n ω ∂law 3 s) / V n ≤ 1/a^3 := by
  have p : 0 < a := by linarith
  have e := cost h hs u p b c (k+4)
  have v : 0 ≤ expBound s := by unfold expBound; positivity
  refine e.trans ((add_le_add (mul_le_mul_of_nonneg_left l (sq_nonneg a))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right x v) (Nat.cast_nonneg _))
      (by norm_num)) (by positivity))).trans ?_)
  have q := div_le_div_of_nonneg_right y (by positivity : 0 ≤ a^4)
  refine le_trans ?_ (q.trans_eq ?_)
  · apply le_of_eq
    field_simp
    ring
  field_simp

variable {C : ℕ}

theorem selection (b : 100000 ≤ B) (x : Ample B) (y : 8^111 ≤ B)
    (c : 100000 ≤ C) (i : Ample C) (z : 8^111 ≤ C)
    (w : 12 ≤ W) (u : 5*period B ≤ W) (f : 2^W ≤ C) :
    ∀ᶠ s : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      V n ≤ slow C (16*W) n ^ (C*(8*(16*W)+8)) ∧
      (∫ ω, Phi s n ω ∂law 3 s) / V n ≤ 1 / slow C (16*W) n^3 := by
  obtain ⟨_,R,_⟩ := (adapt b x y).exists
  filter_upwards [eventually_gt_atTop 0,exchange b x y,adapt c i z] with s sp ex cg
  obtain ⟨P,t,d,hs,dt,h⟩ := cg
  have l := slow_top (B := C) (W := 16*W) (by omega) (by omega)
  let D := C*(8*(16*W)+8)
  filter_upwards [fixed b c w u f R P dt h hs,ex,l.eventually (eventually_ge_atTop 1),
    l.eventually (eventually_ge_atTop (230+5*(2+(D+4)).factorial*expBound s))] with n a e v m
  obtain ⟨p,q,j,k,r⟩ := a
  exact ⟨p,first_price e sp q v j k D p r m⟩

theorem grid (m : ℕ) : ∃ B, 100000 ≤ B ∧ Ample B ∧ 8^111 ≤ B ∧ m ≤ B := by
  let B := max (max 100000 (81^4*320^2)) (max (8^111) m)
  exact ⟨B,(le_max_left ..).trans (le_max_left ..),
    (le_max_right ..).trans (le_max_left ..),
    (le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..)⟩

theorem first_power :
    ∃ (z : ℕ → ℝ) (D : ℕ), 0 < D ∧ Tendsto z atTop atTop ∧
      ∀ᶠ s : ℝ in atTop, ∀ᶠ n in atTop, V n ≤ z n ^ D ∧
        (∫ ω, Phi s n ω ∂law 3 s) / V n ≤ 1 / z n ^ 3 := by
  obtain ⟨B,b,x,y,_⟩ := grid 0
  let W := 12+5*period B
  obtain ⟨C,c,i,z,f⟩ := grid (2^W)
  have w : 12 ≤ W := Nat.le_add_right ..
  exact ⟨slow C (16*W),C*(8*(16*W)+8),Nat.mul_pos (by omega) (by omega),
    slow_top (by omega) (by omega),selection b x y c i z w (Nat.le_add_left ..) f⟩

end MarkedCurrent

end PD3
