module

public import PD3.MatchBill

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

def siteHeat (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3) (x : Root n s m) :=
  if Pool.usable A l x.1 then ∑ i, gateBill (sample A x.1)
    (electric A α x.1) x.1.2.1 (pinAt x.2 i) else 0

theorem siteHeat_nn (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3) (x : Root n s m) :
    0 ≤ siteHeat A l α x := by
  unfold siteHeat
  split
  · exact sum_nonneg fun _ _ => gateBill_nn ..
  exact le_rfl

theorem siteHeat_sum (a : Ready A l) (α : Fin 3) (o : draw n s m) :
    (∑ x, siteHeat A l α (o,x)) ≤ (2 + 4/A.p) *
      (4 * payoff A.B A.r A.k A.p (ceilingW n) l α o) := by
  have hs := a.2.2.2.2.2.2.2.1
  have hp := a.2.2.2.2.2.2.2.2.1
  by_cases w : Pool.usable A l o
  · simp only [siteHeat,ite_eq_left w]
    rw [pin_sum]
    exact (gateBill_sum _ _ (sample_thin a w)).trans
      (mul_le_mul_of_nonneg_left (work_pay a w α) (by positivity))
  simp only [siteHeat,ite_eq_right w,sum_const_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (payoff_nn _ _ _ hs hp
    (by unfold ceilingW; positivity) ..))

theorem active_sum (x : Root n s m) (f g : Button s m → ℝ)
    {c : ℝ} (nn : 0 ≤ c) (gn : ∀ i, 0 ≤ g i)
    (a : ∀ i, x.1.2.1 (pinAt x.2 i) ≠ true → f i = 0)
    (b : ∀ i, |f i| ≤ c + g i) :
    |∑ i, f i| ≤ weight (table n s m) x.1.2.1 x.2 * c + ∑ i, g i := by
  let T := univ.filter fun i : Button s m => x.1.2.1 (pinAt x.2 i) = true
  have h : T.card ≤ Flags.count (Flags.incident (table n s m) x.2) x.1.2.1 := by
    refine card_le_card_of_injOn (pinAt x.2) ?_ (fun _ _ _ _ h => (pin_eq h).2)
    intro i y
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩,(mem_filter.mp y).2⟩
  rw [← sum_subset (subset_univ T) (fun i _ d => a i fun e => d (mem_filter.mpr ⟨mem_univ _,e⟩))]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => b i).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h).trans
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))) nn)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => gn i)

theorem dir_bound (α : Fin 3) (i : Indices 3 n s m) : |direction α i| ≤ 1 := by
  unfold direction ind
  split <;> norm_num

theorem liveFlow_bound (a : Ready A l) (α : Fin 3) (x : Root n s m) :
    |liveFlow A l α x| ≤ 2 * weight (table n s m) x.1.2.1 x.2 := by
  unfold liveFlow
  split
  next w =>
    have y := sample_thin a w
    rw [← pin_flow w]
    have e := active_sum x (fun i => flow (sample A x.1) (direction α) (pinAt x.2 i))
      (fun _ => 0) zero_le_two (fun _ => le_rfl)
      (fun _ h => idle_flow _ _ y h)
      (fun _ => by rw [add_zero]; exact flow_le _ _ y (dir_bound α) _)
    simpa only [sum_const_zero,add_zero,mul_comm] using e
  rw [abs_zero]
  exact mul_nonneg zero_le_two (zero_le_one.trans (one_weight ..))

end Panel
end Gap.Sync

end PD3
