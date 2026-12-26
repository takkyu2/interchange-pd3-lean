module

public import PD3.PriceShort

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

variable {k j : ℕ}

theorem large_steps (x : Polylog w) (J : ℕ) :
    ∃ q : ℕ, J ≤ q ∧ ∀ᶠ n in atTop, w n ≤ (2:ℝ)^steps q n := by
  obtain ⟨q,y⟩ := x
  exact ⟨max q J,le_max_right ..,y.mono fun n b =>
    (le_abs_self _).trans (b.2.trans ((pow_le_pow_right₀ (by linarith [b.1]) (le_max_left ..)).trans
      (step_lower _ (by linarith [b.1]))))⟩

theorem step_min (j n : ℕ) : j ≤ steps j n :=
  Nat.le_mul_of_pos_left _ (by unfold testLevel;omega)

theorem step_mul (j i n : ℕ) : steps (j*i) n = steps j n * i := (Nat.mul_assoc ..).symm

theorem waves (hs : 0 < s) (a : ρ ∈ Set.Icc (0:ℝ) 1) (u : 0 < w n)
    (y : 112*(lastLevel n+1:ℝ)^(k+1)*w n ≤ 2^steps q n) (z : 2*w n ≤ V n)
    (b : Tent.RangeEnd (side n) (lastLevel n))
    (r : (lastLevel n+1:ℝ)^(k+1) *
      (16*(V n)^2*(sideR n)^2*clockMom s 2 * Real.exp (-tests n)) ≤ 1)
    (f : 4*((linePins q n).card:ℝ)^2*(1+tests n) ≤ ρ*V n)
    (g : ((linePins q n).card:ℝ)^2 ≤ V n)
    (d : Fin 3)
    (h : ∀ i ∈ Ico (steps (q*800) n) (lastLevel n+1),
      CurrentBand.average d (linePins q n) s ρ (2^i) ≤ 14*(V n/2^(steps q n))) :
    (∑ i ∈ Ico (steps (q*800) n) (lastLevel n+1),
        (i+1:ℝ)^k * CurrentBand.average d (∅ : Finset (Point 3 n)) s ρ (2^i)) ≤
      1/(w n)*V n := by
  have p := V_pos n
  have y₀ := cap_sum (by positivity : 0 ≤ 14*(V n/2^(steps q n)))
    (steps (q*800) n) (lastLevel n) k
  refine (removed_tail d hs a _ f g b r _).trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    ((sum_le_sum ?_).trans y₀) (by norm_num : (0:ℝ) ≤ 4)) le_rfl) ?_
  swap
  · have t := mul_le_mul_of_nonneg_right y p.le
    have v := mul_le_mul_of_nonneg_right z (show 0 ≤ (2:ℝ)^steps q n by positivity)
    field_simp
    linarith only [t,v]
  intro i l
  have l₀ : i ≤ lastLevel n := Nat.le_of_lt_succ (mem_Ico.mp l).2
  exact (mul_le_mul_of_nonneg_left (h _ l) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))

def Long (s : ℝ) :=
  ∀ k : ℕ, ∀ w : ℕ → ℝ, Scale w → ∃ q Q, ∀ᶠ n in atTop,
    w n ≤ (2:ℝ)^steps q n ∧ ∀ ρ, Region 1 Q n ρ → ∀ d : Fin 3,
      (∑ i ∈ Ico (steps q n) (lastLevel n+1),
       (i+1:ℝ)^k * CurrentBand.average d (∅ : Finset (Point 3 n)) s ρ (2^i)) ≤ 1/w n*V n

theorem long : ∀ᶠ s in atTop, Long s := by
  filter_upwards [CurrentBand.all_scales,eventually_gt_atTop 0] with s a hs
  obtain ⟨p,J,b⟩ := a
  intro k w x
  obtain ⟨q,y,z⟩ := large_steps
    ((((slow_const 112).mul ((last_small.add (slow_const 1)).pow (k+1))).mul x.1).add x.1)
    (p+J+640000)
  obtain ⟨Q,g⟩ := line_ready q
  refine ⟨q*800,Q,?_⟩
  filter_upwards [b 1 zero_lt_one,g,flat_error s k,last_end,z,x.2,
    ((slow_const 2).mul x.1).lt_side,logSide_top.eventually (eventually_ge_atTop 1)]
    with n c f r e z₀ x₀ t u
  have h := step_min q n
  have v : 0 < w n := zero_lt_one.trans_le x₀
  have w₀ : 112*(lastLevel n+1:ℝ)^(k+1)*w n ≤ 2^steps q n := by linarith only [z₀,v]
  have t₀ : 2*w n ≤ V n := by
    rw [vol_cube]
    exact ((le_abs_self _).trans t.le).trans
      (le_self_pow₀ (by linarith [sideR_ge n]) (by decide))
  constructor
  · rw [step_mul]
    exact le_trans ((le_add_of_nonneg_left (by positivity)).trans z₀)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  intro ρ v₀ d
  have b₀ : ρ ∈ Set.Icc (0:ℝ) 1 := ⟨v₀.1.1.le,v₀.1.2⟩
  obtain ⟨y₁,y₂,y₃,y₄,y₅⟩ := f ρ v₀.2.1
  have r₀ := c (steps q n) ρ ((pow_le_pow_right₀ u (by omega : p ≤ q)).trans y₁)
    y₂ b₀ v₀.2.2 (linePins q n) (Subset.refl _) y₃
  refine waves hs b₀ v w₀ t₀ e r y₄ y₅ d ?_
  intro i g₀
  obtain ⟨a₁,a₂⟩ := mem_Ico.mp g₀
  rw [step_mul] at a₁
  have d₀ : J ≤ 2^i := le_trans (by omega : J ≤ i) (Nat.lt_two_pow_self).le
  have f₀ := widths (by omega : 640000 ≤ i)
  have d₁ := r₀ _ _ d₀ f₀.1 f₀.2
    ((Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ a₂))).trans e.1) d
  rwa [min_eq_right (by omega : steps q n ≤ i/800)] at d₁

end Price
end Gap.Sync

end PD3
