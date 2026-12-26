module

public import PD3.PriceCharge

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

abbrev Expense (s : ℝ) :=
  ∀ (n m : ℕ), List (Indices 3 n s m) → Fin 3 → draw n s m → ℝ

def Valued (s : ℝ) (A : Setup) (β : ℝ) (F : Expense s) :=
  ∃ c : ℝ, ∀ w, Scale w → ∃ Q, ∀ᶠ n in atTop, ∀ ρ, Region 1 Q n ρ →
    ∀ᶠ m in atTop, ∀ l : List (Indices 3 n s m), Rich A.B A.p ρ l →
      Funded A β ρ l → ∀ α, Assessed A l ρ (F n m l α) c (1/w n)

variable {F G : Expense s}

theorem Valued.add (p : Valued s A β F) (t : Valued s A β G) :
    Valued s A β (fun n m l i o => F n m l i o + G n m l i o) := by
  obtain ⟨a,u⟩ := p
  obtain ⟨b,v⟩ := t
  refine ⟨8*(a+b),fun w h => ?_⟩
  have d := (scale_const (by norm_num : (1:ℝ) ≤ 2)).mul h
  obtain ⟨Q,x⟩ := u _ d
  obtain ⟨P,y⟩ := v _ d
  refine ⟨max Q P,?_⟩
  filter_upwards [x,y,logSide_top.eventually (eventually_ge_atTop 1)] with n j k z
  intro ρ f
  filter_upwards [j ρ (weaker f z (le_max_left ..)),k ρ (weaker f z (le_max_right ..))]
    with m r t l e d α
  exact ((r l e d α).add (t l e d α)).change (fun _ _ => le_rfl) (by
    exact le_of_eq (by ring))

theorem Valued.change (p : Valued s A β F) (z : ∀ n m (l : List (Indices 3 n s m)),
    Ready A l → ∀ i o, Pool.usable A l o → G n m l i o ≤ F n m l i o) :
    Valued s A β G := by
  obtain ⟨a,u⟩ := p
  refine ⟨a,fun w h => ?_⟩
  obtain ⟨Q,x⟩ := u _ h
  refine ⟨Q,?_⟩
  filter_upwards [x] with n j
  intro ρ f
  filter_upwards [j ρ f] with m r l e d α
  exact (r l e d α).change (z n m l d.1 α) le_rfl

theorem Valued.scale {c : ℝ} (p : Valued s A β F) (z : 0 ≤ c) :
    Valued s A β (fun n m l i o => F n m l i o * c) := by
  obtain ⟨a,u⟩ := p
  refine ⟨c^4*a,fun w h => ?_⟩
  obtain ⟨Q,x⟩ := u _ ((scale_const (le_add_of_nonneg_left z : 1 ≤ c+1)).mul h)
  refine ⟨Q,?_⟩
  filter_upwards [x,h.2] with n j y
  intro ρ f
  filter_upwards [j ρ f] with m r l e d α
  refine ((r l e d α).scale z).change (fun _ _ => le_rfl) ?_
  have b := zero_lt_one.trans_le y
  rw [mul_one_div,div_le_div_iff₀ (by positivity) b]
  linarith

theorem Valued.left {c : ℝ} (p : Valued s A β F) (z : 0 ≤ c) :
    Valued s A β (fun n m l i o => c * F n m l i o) :=
  (p.scale z).change (fun _ _ _ _ _ _ _ => (mul_comm ..).le)

theorem fixed_cost {c : ℝ} (e : ∀ n m (l : List (Indices 3 n s m)) ρ, Rich A.B A.p ρ l →
      Funded A β ρ l → ∀ α, Assessed A l ρ (F n m l α) c 0) :
    Valued s A β F := by
  refine ⟨c,fun w h => ⟨0,?_⟩⟩
  filter_upwards [h.2] with n b
  have p := zero_lt_one.trans_le b
  intro ρ _
  exact Eventually.of_forall fun m l r d α =>
    (e n m l ρ r d α).change (fun _ _ => le_rfl) (by positivity)

theorem Suitable.net (a : Suitable s A β q) :
    Valued s A β (fun n _ _ i o => netSquare i o * network A.B A.r s A.p n) := by
  obtain ⟨hs,e,hp,h,_⟩ := a.1.1
  refine ⟨0,fun w j => ?_⟩
  obtain ⟨Q,g⟩ := a.2.2.1 A e hp (by linarith) _ j
  refine ⟨Q,?_⟩
  filter_upwards [g] with n t
  intro ρ v
  filter_upwards [t ρ v] with m r l _ d α
  apply tiny
  · intro o
    exact mul_nonneg (sq_nonneg _) (netCost_nn _ _ _ _ (by positivity)
      (by unfold ceilingW;positivity) hp)
  rw [Law.mul_const]
  exact r α

end Price
end Gap.Sync

end PD3
