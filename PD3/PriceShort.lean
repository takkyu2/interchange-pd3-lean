module

public import PD3.PriceFlow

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

open Panel
variable {k : Key s m} {T : ℕ}

def block (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3) (h : ℕ) (x : Root n s m) :=
  ∑ i ∈ Ico 0 (min h (lastLevel n+1)), (i+1:ℝ)^(A.k+2) * smoothed A l α (2^i) x ^ 2

def spanCost (k h n : ℕ) :=
  ((lastLevel n:ℝ)+1) * (((lastLevel n:ℝ)+1)^(k+2) * ((2:ℝ)^h * (2*ceilingW n))^2)

theorem block_reads (j : Ready A l) (h : ℕ) (α : Fin 3) :
    Reads A l (2^h+1) (block A l α h) := by
  intro D H t x y p q e
  refine sum_congr rfl fun i g => ?_
  have d := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℕ))
    (lt_of_lt_of_le (mem_Ico.mp g).2 (min_le_left ..)).le
  rw [smooth_reads j (by positivity : 0 < (2:ℕ)^i) (Nat.add_le_add_right d 1) α D H t x y p q e]

theorem block_bound (j : Ready A l) (z : 2*2^h < side n) (α : Fin 3) (x : Root n s m) :
    |block A l α h x| ≤ spanCost A.k h n := by
  unfold block spanCost
  rw [abs_of_nonneg (sum_nonneg fun i _ => by positivity)]
  refine (sum_le_sum (g := fun _ => ((lastLevel n:ℝ)+1)^(A.k+2) *
      ((2:ℝ)^h * (2*ceilingW n))^2) ?_).trans ?_
  · intro i g
    obtain ⟨u,v⟩ := lt_min_iff.mp (mem_Ico.mp g).2
    have d := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℕ)) u.le
    have a : 0 ≤ ceilingW n := by unfold ceilingW; positivity
    have t := smooth_bound (α := α) j (by positivity : 0 < (2:ℕ)^i) (by omega) x
    rw [← sq_abs (smoothed ..)]
    push_cast at t
    have l₀ : i ≤ lastLevel n := by omega
    exact mul_le_mul (by gcongr) (pow_le_pow_left₀ (abs_nonneg _)
      (t.trans (by gcongr;norm_num)) _) (by positivity) (by positivity)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.sub_zero]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right h (lastLevel n + 1))
    (by positivity)

theorem block_eval (b : Pool.usable A l o) (α : Fin 3) (h : ℕ) :
    spatial (block A l α h) o =
      (∑ i ∈ Ico 0 (min h (lastLevel n+1)),
       (i+1:ℝ)^(A.k+2) * Tent.band (tor n) (sceneFlow α o) (2^i)) / V n := by
  unfold spatial block
  rw [sum_comm]
  simp only [smoothed,smear,liveFlow,ite_eq_left b,← mul_sum,Tent.band]

theorem block_zero (b : ¬Pool.usable A l o) (α : Fin 3) (h : ℕ) :
    spatial (block A l α h) o = 0 := by
  simp [spatial,block,smoothed,smear,liveFlow,b]

theorem slow_steps (q : ℕ) : Slow (fun n => 2^steps q n) := by
  simpa only [Slow,Nat.cast_pow,Nat.cast_ofNat,step_capacity] using tests_small.pow q

theorem ceiling_scale : Scale ceilingW :=
  ⟨(slow_const 2).add (slow_log.pow 2),Eventually.of_forall fun n =>
    by unfold ceilingW; linarith [sq_nonneg (logSide n)]⟩

theorem span_slow (k q : ℕ) : Polylog (fun n => spanCost k (steps q n) n) := by
  have u := last_small.add (slow_const 1)
  have t : Polylog (fun n => (2:ℝ)^steps q n) := by
    simpa only [step_capacity] using tests_small.pow q
  exact u.mul ((u.pow _).mul ((t.mul ((slow_const 2).mul ceiling_scale.1)).pow 2))

theorem Precise.short (g : Precise s) (hs : 0 < s) (hp : 0 < A.p) (z : A.p ≤ 1)
    (v : Scale w) (q : ℕ) (β : ℝ) :
    ∃ Q, ∀ᶠ n in atTop, ∀ ρ, Region 1 Q n ρ → ∀ᶠ m in atTop,
      ∀ l : List (Indices 3 n s m), Funded A β ρ l → ∀ α,
        let f := Price.spatial (block A l α (steps q n))
        (lot n s ρ A.p m).E (fun o => |f o - (lot n s ρ A.p m).E f|) ≤ 1/w n := by
  obtain ⟨Q,t⟩ := g.spatial hs hp z ((slow_steps q).add (constant 1)) v
    (scale_abs (span_slow A.k q)) β
  refine ⟨Q,?_⟩
  filter_upwards [t,((constant 2).mul (slow_steps q) : Slow _).lt_side] with n b y
  have j := (le_abs_self _).trans_lt y
  unfold sideR at j
  intro ρ d
  filter_upwards [b ρ d] with m e l h α
  exact e l h _ (block_reads h.1 _ α) fun x =>
    (block_bound h.1 (by exact_mod_cast j) α x).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

end Price
end Gap.Sync

end PD3
