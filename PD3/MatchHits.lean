module

public import PD3.MatchMix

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

def loadAt (x : Root n s m) (z : Vec) :=
  weight (table n s m) x.1.2.1 (place x z)

def countAt (P : Panel Ω s m) (c : Cube B) (ω : Ω) :=
  ∑ i : Button s m, ∑ b : Bool, ind (P.focus ((c,i),b) ω)

theorem countAt_nn (P : Panel Ω s m) (c : Cube B) (ω : Ω) :
    0 ≤ P.countAt c ω :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => (ind_mem _).1

theorem countAt_le (P : Panel Ω s m) (c : Cube B) (ω : Ω) :
    P.countAt c ω ≤ 2 * loadAt (P.src ω).2.2 c.val := by
  let x := (P.src ω).2.2
  let y := place x c.val
  let F := Flags.incident (table (P.src ω).1 s m) y
  let T := univ.filter fun i : Button s m => x.1.2.1 (pinAt y i) = true
  have h : T.card ≤ Flags.count F x.1.2.1 := by
    refine card_le_card_of_injOn (pinAt y) ?_ (fun _ _ _ _ h => (pin_eq h).2)
    intro i a
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩,(mem_filter.mp a).2⟩
  have e : P.countAt c ω = 2 * T.card := by
    have t : ∑ i : Button s m, ind (x.1.2.1 (pinAt y i) = true) = T.card := by
      refine (sum_subset (subset_univ T) (fun i _ a =>
        show ind (x.1.2.1 (pinAt y i) = true) = 0 from ind_false (fun e =>
          a (mem_filter.mpr ⟨mem_univ _,e⟩)))).symm.trans ?_
      rw [← mul_one (T.card:ℝ),← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun i h => ind_true (mem_filter.mp h).2
    rw [← t,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool,two_mul]
    rfl
  rw [e]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr h).trans
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))) zero_le_two

variable {β σ : ℝ} {ok : Both n t s m → Prop}

theorem load_moment (a : Funded A β ρ l) (z : Vec) (k : ℕ) :
    (rooted (lot n s ρ A.p m)).E (fun x => loadAt x z ^ k) ≤ clockCost s A.p k := by
  have e := (root_fixed (lot n s ρ A.p m)).1 z
    (fun x => weight (table n s m) x.1.2.1 x.2 ^ k)
  refine e.trans_le ?_
  rw [root_mean,div_le_iff₀ (V_pos n),mul_comm]
  obtain ⟨_,_,_,_,_,_,_,_,hp,_,hq,_⟩ := a.1
  have t := moment_sum (ρ*V n) hq hp a.2.1 a.2.2.1 k
  rw [vol_eq] at t
  exact t

theorem team_load (a : Funded A β ρ l) (b : Funded A β σ L) (ok : Both n t s m → Prop)
    (H : ℕ) (z : Vec) (k : ℕ) :
    let P := team A ρ σ l L H ok
    P.prob.E (fun y => loadAt (P.src y).2.2 z ^ k) ≤ clockCost s A.p k := by
  dsimp only [team,pooled]
  rw [half_E,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add (load_moment a z k) (load_moment b z k)).trans_eq (by ring)

theorem team_count (a : Funded A β ρ l) (b : Funded A β σ L) (ok : Both n t s m → Prop)
    (H : ℕ) (c : Cube B) :
    let P := team A ρ σ l L H ok
    P.prob.E (fun y => (P.countAt c y)^2) ≤ 4 * clockCost s A.p 2 := by
  let P := team A ρ σ l L H ok
  refine le_trans (b := P.prob.E (fun y => 4 * (loadAt (P.src y).2.2 c.val)^2))
    (P.prob.mono fun y => ?_) ?_
  · exact (pow_le_pow_left₀ (P.countAt_nn c y) (P.countAt_le c y) 2).trans_eq (by ring)
  rw [Law.const_mul]
  exact mul_le_mul_of_nonneg_left (team_load a b ok H c.val 2) (by norm_num)

theorem rare_payment {W : Type} [Fintype W] (μ : Law W) {g : W → ℝ} {Y : W → Prop}
    {a b : ℝ} (p : 0 < a) (u : μ.E (fun x => (g x)^2) ≤ b) (v : μ.prob Y ≤ a^4) :
    μ.E (fun x => (a^2 + ind (Y x)) * g x) ≤ a^2 * (2*b + 2) := by
  refine le_trans (b := μ.E (fun x => a^2 * (2*(g x)^2 + 1) + ind (Y x) / a^2))
    (μ.mono fun x => ?_) ?_
  · have win : ind (Y x) * g x ≤ a^2 * (g x)^2 + ind (Y x) / a^2 := by
      rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
      by_cases h : Y x
      · rw [ind_true h]
        linarith only [sq_nonneg (a^2*g x-1/2)]
      rw [ind_false h]
      linarith only [sq_nonneg (a^2*g x)]
    linarith only [win,sq_nonneg (a*(g x-1/2)),sq_nonneg a]
  simp_rw [div_eq_mul_inv]
  rw [Law.add,Law.const_mul,Law.add,Law.const_mul,Law.const,Law.mul_const]
  have t : μ.prob Y * (a^2)⁻¹ ≤ a^2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact v.trans_eq (by ring)
  change _ + μ.prob Y * (a^2)⁻¹ ≤ _
  linarith only [t,mul_le_mul_of_nonneg_left u (sq_nonneg a)]

end Panel
end Gap.Sync

end PD3
