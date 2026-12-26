module

public import PD3.AxisEnvelope
public import PD3.Paths

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace VectorOrder
open Gap Gap.Wind Marks Pulse Pin TraceArc MarkedCurrent PD3.Dyadic Real
set_option synthInstance.maxSize 512
variable {s H L ε : ℝ} {n r m : ℕ} {d : Fin 3} {ω : Ω} {σ : State n}
  {I : Type} [Fintype I] [DecidableEq I]

abbrev Test (I : Type) := Finset I → Equiv.Perm I → (I → ℝ) → (I → R3) → ℝ

def Small (f : Test I) (L : ℝ) := ∀ S ρ a b, |f S ρ a b| ≤ L

def Smooth (f : Test I) (H : ℝ) :=
  ∀ S ρ a b c d (u : ℝ), 0 ≤ u → (∀ i j, |a i-c i|+|b i j-d i j| ≤ u) →
    |f S ρ a b - f S ρ c d| ≤ H*u

def offer (x : I → Point 3 n) (r : ℕ) (f : Test I)
    (g : Fin 3 → Point 3 n → Point 3 n → ℝ) (ξ : State n) (ρ : Equiv.Perm I) :=
  f (roster ξ x r) ρ (receipt ξ x (mass n)) (fun i d => receipt ξ x (g d) i)

theorem offer_changes {f : Test I} (b : Smooth f H) (x : I → Point 3 n) :
    Changes x r (offer x r f (axisValue n)) (fun σ => H * ∑ d, adjust n r σ d) := by
  intro ξ e i j d a y τ k l p q c ρ
  have z := (stable_roster e).1.1
  have o := (rewire_good e d a y p q c.flip).2.2.1
  rw [offer,offer,o]
  refine b _ _ _ _ _ _ _ (sum_nonneg fun d _ => adjust_nn ..) (fun t d => ?_)
  have w := V_pos n
  exact (add_le_add
    (move_receipt z c p q (mass_le (n := n)) (mass_range ξ r)
      (one_div_pos.mpr w).le (div_nonneg (Nat.cast_nonneg r) w.le) t)
    (move_receipt z c p q (value_fits d) (component_cap d ξ r)
      (move_pos n).le (cap_nn ..) t)).trans
        (single_le_sum (f := adjust n r ξ) (fun _ _ => adjust_nn ..) (mem_univ d))

def vectorDelta (σ : State n) (r : ℕ) (g : Fin 3 → Point 3 n → Point 3 n → ℝ)
    (f : Test I) :=
  (batch I (Point 3 n)).E (fun x =>
    (shuffle (roster σ x r)).E (offer x r f g σ) - offer x r f g σ (Marks.order σ x))

theorem vector_delta (hs : 0 < s) (h : Pulse.Exchange (spatialLaw s n) r ε) (hL : 0 ≤ L)
    (hH : 0 ≤ H) {f : Test I} (a : Small f L) (b : Smooth f H) :
    |(spatialLaw s n).E (fun σ => vectorDelta σ r (axisValue n) f)| ≤
      bill s n r (Fintype.card I) L (H*3) ε := by
  have t := sample_order h hL (G := fun x => offer x r f (axisValue n))
    (fun x σ ρ => a ..) (fun σ => mul_nonneg hH (sum_nonneg fun _ _ => adjust_nn ..))
    (offer_changes (r := r) b)
  simp only [sample,Law.pair_E,Law.const_mul,adjust_mean hs,Marks.lossRate,shortage,vol_eq] at t
  simp only [vectorDelta,Law.sub,Marks.bill,mul_assoc H]
  exact t

end VectorOrder

end PD3
