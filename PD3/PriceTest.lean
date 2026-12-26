module

public import PD3.PriceApprox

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

variable {Y : Type} [Fintype Y] {P : Law Y} {F G : Y → ℝ} {a b c : ℝ}

variable {H Z : Y → ℝ} {K : ℝ}

theorem young (p : 0 < ε) (a b : ℝ) : a*b ≤ ε*a^2 + b^2/ε := by
  rw [← sub_le_iff_le_add',le_div_iff₀ p]
  nlinarith only [sq_nonneg (ε*a-b),sq_nonneg (ε*a+b),sq_nonneg b,sq_nonneg (ε*a)]

theorem point (p : 0 < ε) (q : 0 < c) (z : 0 ≤ K)
    {x y u d : ℝ} (h : 0 ≤ x) (v : x ≤ d) (t : y ≤ u) :
    x*u ≤ K*x + ε*x^2 + (c*|u-K| + y^4/c^2)/ε + d*|u-y| := by
  have g : x*(y-K) ≤ ε*x^2 + (c*|u-K| + y^4/c^2)/ε := by
    by_cases a : y ≤ K
    · exact (mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr a)).trans (by positivity)
    have b : 0 ≤ y-K := sub_nonneg.mpr (not_le.mp a).le
    refine (young p x _).trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ p.le))
    by_cases j : y ≤ c
    · rw [_root_.sq]
      exact (mul_le_mul (by linarith : y-K ≤ c)
        ((sub_le_sub t (le_refl K)).trans (le_abs_self _)) b q.le).trans
        (le_add_of_nonneg_right (by positivity))
    have j₀ := pow_le_pow_left₀ q.le (le_of_not_ge j) 2
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀ (by positivity : 0 < c^2)]
    exact (mul_le_mul (pow_le_pow_left₀ b (sub_le_self _ z) 2) j₀ (by positivity)
      (by positivity)).trans_eq (by ring)
  have e := mul_le_mul v (le_abs_self (u-y)) (sub_nonneg.mpr t) (h.trans v)
  linarith only [g,e]

theorem Approximated.test (v : Approximated P F a b) (p : 0 < ε) (q : 0 < c)
    (z : 0 ≤ K) (e : 0 ≤ δ)
    (h : ∀ x, 0 ≤ H x) (t : ∀ x, H x ≤ δ) :
    P.E (fun x => H x * F x) ≤ K * P.E H + ε * P.E (fun x => H x ^ 2) +
       (c * P.E (fun x => |F x-K|) + a/c^2)/ε + δ*b := by
  obtain ⟨g,_,w,y,r⟩ := v
  refine (P.mono fun x => point p q z (h x) (t x) (w x)).trans ?_
  simp only [div_eq_mul_inv,Law.add,Law.mul_const,Law.const_mul]
  gcongr

theorem choose_test (p : 0 < ε) (a : ℝ) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ (c*δ+a/c^2)/ε + δ ≤ ε := by
  let c := 1 + 4*|a|/ε^2
  have y : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have z : 0 < c := zero_lt_one.trans_le y
  let δ := ε^2/(4*(c+ε))
  have j : 0 < δ := by unfold δ;positivity
  have f : 4*a/ε^2 ≤ c^2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self a)
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity)).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ y (by decide)))
  have h : a/c^2 ≤ ε^2/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ (by positivity)] at f
    linarith only [f]
  have e : δ*(4*(c+ε)) = ε^2 := by unfold δ; field_simp
  refine ⟨c,δ,z,j,?_⟩
  rw [← le_sub_iff_add_le,div_le_iff₀ p]
  linarith only [h,e,sq_nonneg ε]

theorem tail_point (p : 0 < ε) (q : 0 < c) (a b : ℝ) :
    a * b ≤ min a c * b + ε * a^2 + b^4/(ε^3*c^2) := by
  by_cases y : a ≤ c
  · rw [min_eq_left y,add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have d := le_of_not_ge y
  have v := q.trans_le d
  rw [min_eq_right d]
  by_cases t : b ≤ ε*a
  · have h := mul_le_mul_of_nonneg_left t (sub_nonneg.mpr d)
    linarith only [h,show 0 ≤ ε*a*c by positivity,show 0 ≤ b^4/(ε^3*c^2) by positivity]
  have e := le_of_not_ge t
  have z := (mul_pos p v).trans_le e
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [le_div_iff₀ (by positivity)]
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos p v).le e 3) z.le
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q.le d 2)
    (show 0 ≤ a*b*ε^3 by positivity)
  linarith only [u,g]

def WeakTest (P : Law Y) (K ε : ℝ) (H Z : Y → ℝ) :=
  P.E (fun x => H x * Z x) ≤ K * P.E H + 2*ε*(P.E (fun x => H x^2) + 1)

theorem weighted (v : Approximated P F a b) (p : 0 < ε) (q : 0 < c)
    (z : 0 ≤ K) {D : ℝ} (t : 0 < D)
    (h : ∀ x, 0 ≤ H x)
    (r : P.E (fun x => min (H x) D * Z x) ≤ P.E (fun x => min (H x) D * F x))
    (m : P.E (fun x => Z x^4)/(ε^3*D^2) ≤ ε)
    (e : P.E (fun x => |F x-K|) ≤ δ) (g : D*b ≤ δ)
    (y : (c*δ+a/c^2)/ε + δ ≤ ε) : WeakTest P K ε H Z := by
  have u := v.test p q z t.le (H := fun x => min (H x) D)
    (fun _ => le_min (h _) t.le) (fun _ => min_le_right ..)
  have x := mul_le_mul_of_nonneg_left
    (P.mono (f := fun x => min (H x) D) (g := H) fun _ => min_le_left ..) z
  have i := mul_le_mul_of_nonneg_left (P.mono fun x =>
    pow_le_pow_left₀ (le_min (h x) t.le) (min_le_left ..) 2) p.le
  have o := div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left e q.le) (le_refl (a/c^2))) p.le
  have j := P.mono fun x => tail_point p t (H x) (Z x)
  simp only [div_eq_mul_inv,Law.add,Law.const_mul,Law.mul_const] at j
  rw [← div_eq_mul_inv] at j
  unfold WeakTest
  linarith only [u,x,i,r,m,o,y,g,j]

end Price
end Gap.Sync

end PD3
