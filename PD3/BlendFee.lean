module

public import PD3.BlendCost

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

open Wind CurrentBand
variable {h : ℕ} {β σ δ ε : ℝ} {ok : Both n t s m → Prop}
set_option synthInstance.maxSize 1024

def blendFee (P : Panel Ω s m) (c : Bool) (ι α : Fin 3) (z v : Vec) (ω : Ω) :=
  if c then dualScore P.setup (P.src ω).2.1 ι α (Pool.anchor P.setup (P.src ω).2.1 α
    (moveRoot z (P.src ω).2.2)) (moveRoot v (P.src ω).2.2)
  else blankScore P.setup (P.src ω).2.1 ι (moveRoot v (P.src ω).2.2)

theorem blend_bound (a : P.Wide) (c : Bool) (ι α : Fin 3) (g : Close R z v)
    (q : 0 < δ) (x : Ω) :
    |P.blendFee c ι α z v x| ≤ loadAt (P.src x).2.2 v *
      (2+3/δ+4*((R+2)*P.spreads α z (R+1) x)) + δ * P.heat α v x := by
  cases c
  · refine (blank_bound (a x) ι (P.src x).2.2 v).trans ?_
    have y : 0 ≤ P.spreads α z (R+1) x := spreads_nn ..
    exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity : 0 ≤ 3/δ)).trans
      (le_add_of_nonneg_right (by positivity))) (zero_le_one.trans (one_weight ..))).trans
        (le_add_of_nonneg_right (mul_nonneg q.le (siteHeat_nn ..)))
  exact dual_window (a x) ι α (P.src x).2.2 g q

theorem scarce_blend (a : Funded A β ρ l) (b : Funded A β σ L) (ok : Both n t s m → Prop)
    (H : ℕ) (c : Bool) (ι α : Fin 3) {w : Both n t s m → ℝ} (g : Close R z v)
    (h : Scarce (pooled n t s ρ σ A.p m) δ w) :
    let P := team A ρ σ l L H ok
    P.prob.E (fun x => w x * |P.blendFee c ι α z v x|) ≤ δ * expense A s β R := by
  intro P
  let f x := loadAt (P.src x).2.2 v
  have nn (x) : 0 ≤ f x := zero_le_one.trans (one_weight ..)
  have d := h.1
  have t : P.Wide := team_wide a.1 b.1
  have k := scarce_load h nn (team_load a b ok H v 2)
  have r := scarce_spreads a b ok H α z (R+1) h (team_load a b ok H v 8)
  let Q x := (2+3/δ)*(w x*f x) + 4*(R+2)*(w x * (f x * P.spreads α z (R+1) x)) +
    δ * P.heat α v x
  refine le_trans (b := P.prob.E Q) (P.prob.mono fun x => ?_) ?_
  · have y : |P.blendFee c ι α z v x| ≤ f x *
        (2+3/δ+4*((R+2)*P.spreads α z (R+1) x)) + δ * P.heat α v x :=
      blend_bound t c ι α g d x
    refine (mul_le_mul_of_nonneg_left y (h.2.2.1 x)).trans ?_
    rw [mul_add]
    unfold Q
    exact add_le_add (by ring_nf; exact le_rfl)
      (mul_le_of_le_one_left (mul_nonneg d.le (siteHeat_nn ..)) (h.2.2.2.1 x))
  unfold Q
  rw [Law.add,Law.add,Law.const_mul,Law.const_mul,Law.const_mul]
  have j : (2+3/δ)*δ^2 ≤ 5*δ := by
    rw [add_mul,div_mul_eq_mul_div,show 3*δ^2/δ = 3*δ by field_simp]
    nlinarith [h.2.1]
  have u := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 2+3/δ)
  rw [← mul_assoc (2+3/δ)] at u
  have p := cost_positive s A.p 2
  refine (add_le_add (add_le_add (u.trans (mul_le_mul_of_nonneg_right j
    (by positivity))) (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (4:ℝ)*(R+2))))
    (mul_le_mul_of_nonneg_left (team_heat a b ok H α v) d.le)).trans_eq ?_
  unfold expense
  ring
end Panel
end Gap.Sync

end PD3
