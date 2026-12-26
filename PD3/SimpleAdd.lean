module

public import PD3.AverageSimple

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open MeshLift Current Toth34.Route
set_option synthInstance.maxSize 512
variable {s p : ℝ} {n j : ℕ} {ω : Ω} {x : Point 3 n} {P : Finset (Point 3 n)}

open Gap.Wind Real
variable {a : ℝ}

theorem leg_sum (s : ℝ) (n : ℕ) (ω : Ω) (x : Loc) (a b : ℕ) :
    S s n ω x (a+b) = S s n ω x a + S s n ω ((box s n ω)^[a] x) b := by
  unfold S
  rw [sum_range_add]
  congr 1
  exact sum_congr rfl fun j _ => by rw [add_comm a j,iterate_add_apply]

theorem segment_split (s : ℝ) (n : ℕ) (ω : Ω) (x : Loc) (a b : ℕ) :
    siteTerm s n (a+b-1) (a+b) x ω ≤
    2 * (siteTerm s n (a-1) a x ω + siteTerm s n (b-1) b ((box s n ω)^[a] x) ω) := by
  have l := long_shift (box_inj s n ω) x (b-1) a
  simp only [siteTerm,l,timeSq,leg_sum,Pi.add_apply,Int.cast_add]
  by_cases k : Long (box s n ω) x (a+b-1)
  · have u : Long (box s n ω) x (a-1) := fun j h => k j (by omega)
    have v : Long (box s n ω) x (b-1) := fun j h => k j (by omega)
    rw [ite_eq_left k,ite_eq_left u,ite_eq_left v]
    nlinarith only [sq_nonneg ((S s n ω x a 0 : ℝ) - S s n ω ((box s n ω)^[a] x) b 0)]
  rw [ite_eq_right k]
  split_ifs <;> positivity

theorem space_split (s : ℝ) (n : ℕ) (ω : Ω) (a b : ℕ) :
    spaceAvg s n (a+b-1) (a+b) ω ≤
    2 * (spaceAvg s n (a-1) a ω + spaceAvg s n (b-1) b ω) := by
  have k := sum_le_sum (s := sites 3 n) fun x _ => segment_split s n ω x a b
  have z := sum_reindex (sites 3 n) ((box s n ω)^[a]) ((box_inj s n ω).iterate _)
    (fun _ hx => iterate_mem (box_mem s n ω) hx _) (fun x => siteTerm s n (b-1) b x ω)
  rw [← mul_sum,sum_add_distrib,z] at k
  unfold spaceAvg
  rw [← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right k (V_pos n).le

theorem arc_split (hs : 0 < s) (n a b : ℕ) :
    arcMoment s n (a+b) ≤ 2*(arcMoment s n a + arcMoment s n b) := by
  have u := avg_int hs n (a-1) a
  have v := avg_int hs n (b-1) b
  have k := integral_mono (avg_int hs n (a+b-1) (a+b)) ((u.add v).const_mul 2)
    (fun ω => space_split s n ω a b)
  simp only [Pi.add_apply,integral_const_mul,integral_add u v,avg_expect hs] at k
  exact k

end Pin

end PD3
