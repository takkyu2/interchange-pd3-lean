module

public import PD3.MatchSweep

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Rewind

def conflict (n : ℕ) (s p : ℝ) :=
  let b : ℝ := (bonds 3 n).card
  b^2 * (s/p) * (b*(s/p)+2) / p

theorem collision_le {I : Type} [Fintype I] [DecidableEq I] (L : List (List I))
    (d : L.flatten.Nodup) (f : I → Law Bool) :
    (joint f).prob (bad L) ≤ risk f (bad L) := by
  apply Law.mono
  intro w
  by_cases a : bad L w
  · have t : 1 ≤ Rewind.size w := by
      obtain ⟨l,h,v⟩ := a
      obtain ⟨i,_,_,_,_,b,_⟩ := two ((List.nodup_flatten.mp d).1 l h) v
      have g : 0 < Flags.count univ w :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,b⟩⟩
      unfold Rewind.size
      exact_mod_cast g
    rw [ind_true a,one_mul]
    exact t
  rw [ind_false a,zero_mul]

theorem serial_prob (n : ℕ) (hs : 0 < s) (hp : 0 < p)
    (h : stepSize s m ≤ 1) (b₀ : stepSize s m ≤ p) :
    (Flags.marks (Indices 3 n s m) (chance s m) p).prob (fun w => ¬Serial w) ≤
      conflict n s p * stepSize s m := by
  let I := Indices 3 n s m
  let q := chance s m / p
  let b : ℝ := (bonds 3 n).card
  let k : ℝ := slots s m
  obtain ⟨nq,sq,_,ku,_⟩ := mesh_bounds (tor n) hs m h
  have v : 0 ≤ q := div_nonneg nq.le hp.le
  have a (_ : I) : (Law.coin q).mass true = q :=
    Law.coin_true v ((div_le_one hp).mpr (sq.trans b₀))
  have j := rows_nd n s m
  simp only [Serial,not_not]
  refine ((collision_le _ j (fun _ => Law.coin q)).trans (sweep_risk a j v row_length)).trans ?_
  have z : Fintype.card I = (bonds 3 n).card * slots s m := by
    simp [I,Indices,Inputs,Gate,slots]
    ring
  rw [Rewind.fee,z,Nat.cast_mul,rows,List.length_map,ticks_length]
  have e : 0 ≤ k := Nat.cast_nonneg _
  have e' : 0 ≤ b := Nat.cast_nonneg _
  have t : k*q ≤ s/p := by
    rw [show k*q = k * chance s m / p by unfold q; ring]
    exact div_le_div_of_nonneg_right ku hp.le
  change k * (b^2 * (q^2 * (b*k*q + 2))) ≤ b^2 * (s/p) * (b*(s/p)+2) / p * stepSize s m
  rw [show k * (b^2 * (q^2 * (b*k*q+2))) = b^2*(k*q)*(b*(k*q)+2)*q by ring,
    div_mul_eq_mul_div, mul_div_assoc]
  have y : q ≤ stepSize s m / p := div_le_div_of_nonneg_right sq hp.le
  gcongr

theorem serial_limit (n : ℕ) (hs : 0 < s) (hp : 0 < p) (ρ : ℝ) :
    Tendsto (fun m => (lot n s ρ p m).prob (fun o => ¬Serial o.2.1)) atTop (𝓝 0) := by
  have z := (limit_size s).const_mul (conflict n s p)
  rw [mul_zero] at z
  refine squeeze_zero' (Eventually.of_forall fun m =>
    Law.nonneg_E _ fun _ => by unfold ind;split <;> norm_num) ?_ z
  filter_upwards [(limit_size s).eventually (ge_mem_nhds hp),
    (limit_size s).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with m b c
  unfold Law.prob lot
  rw [candidate_law _ _ _ (fun h => ind (¬Serial h))]
  exact serial_prob n hs hp c b

end Gap.Sync

end PD3
