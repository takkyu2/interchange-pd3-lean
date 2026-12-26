module

public import PD3.MatchScarce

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

variable {β σ δ ε : ℝ} {ok : Both n t s m → Prop}

def expense (A : Setup) (s β : ℝ) (R : ℕ) :=
  5 * (clockCost s A.p 2 + 1) +
    4 * (R+2) * volume (R+1) * (β + clockCost s A.p 8 + 1) + (2 + 4/A.p) * (4*β)

theorem scarce_fee (a : Funded A β ρ l) (b : Funded A β σ L) (ok : Both n t s m → Prop)
    (H : ℕ) (α : Fin 3) {w : Both n t s m → ℝ} (g : Close R z v)
    (h : Scarce (pooled n t s ρ σ A.p m) δ w) :
    let P := team A ρ σ l L H ok
    P.prob.E (fun x => w x * |P.anchoredFee α z v x|) ≤ δ * expense A s β R := by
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
  · have y : |P.anchoredFee α z v x| ≤ f x *
        (2+3/δ+4*((R+2)*P.spreads α z (R+1) x)) + δ * P.heat α v x :=
      score_window (t x) α (P.src x).2.2 g d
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

theorem faint_factor (a : Funded A β ρ l) (b : Funded A β σ L) (ok : Both n t s m → Prop)
    (H : ℕ) (α : Fin 3) {f : Both n t s m → ℝ} {c : ℝ}
    (z : Vec) (R : ℕ) (d : 0 < δ) (dd : δ ≤ 1)
    (h : (pooled n t s ρ σ A.p m).E (fun x => f x ^ 2) ≤ δ^10)
    (e : (pooled n t s ρ σ A.p m).E (fun x => f x ^ 8) ≤ c) :
    let P := team A ρ σ l L H ok
    P.prob.E (fun x => f x * P.spreads α z R x) ≤
      δ * volume R * (2*β+c+3) := by
  intro P
  let w x := ind (δ < f x)
  have g : Scarce P.prob δ w := by
    refine ⟨d,dd,fun _ => (ind_mem _).1,fun _ => (ind_mem _).2,?_⟩
    rw [← mul_le_mul_iff_right₀ (pow_pos d 2),← Law.const_mul,← pow_add]
    refine le_trans (P.prob.mono fun x => ?_) h
    by_cases r : δ < f x
    · rw [show w x = 1 from ind_true r,mul_one]
      exact pow_le_pow_left₀ d.le r.le _
    rw [show w x = 0 from ind_false r,mul_zero]
    exact sq_nonneg _
  have q : Scarce P.prob 1 (fun _ => 1) :=
    ⟨zero_lt_one,le_rfl,fun _ => zero_le_one,fun _ => le_rfl,by rw [Law.const,one_pow]⟩
  have p := scarce_spreads a b ok H α (f := fun _ => 1) (c := 1) z R q
    (by rw [one_pow,Law.const])
  simp only [one_mul] at p
  have k := scarce_spreads a b ok H α z R g e
  refine le_trans (b := P.prob.E fun x =>
    w x * (f x * P.spreads α z R x) + δ * P.spreads α z R x) (P.prob.mono fun x => ?_) ?_
  · rw [← mul_assoc,← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (spreads_nn ..)
    unfold w ind
    split
    · linarith
    next h => simpa using le_of_not_gt h
  rw [Law.add,Law.const_mul]
  exact (add_le_add k (mul_le_mul_of_nonneg_left p d.le)).trans_eq (by ring)

end Panel
end Gap.Sync

end PD3
