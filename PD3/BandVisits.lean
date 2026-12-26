module

public import PD3.BandResidual

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Real
variable {w : List Bond3} {y x : Point 3 n} {e : Bond3}

def rings (u : Bond3) : List Bond3 → ℝ
  | [] => 0
  | t::v => ind (t = u) + rings u v

theorem rings_nn (u : Bond3) (v : List Bond3) : 0 ≤ rings u v := by
  induction v with
  | nil => exact le_rfl
  | cons t v ih => exact add_nonneg (ind_mem _).1 ih

theorem cross_single (he : e ∈ bonds 3 n) (z : Loc) :
    (∑ y : Point 3 n, |(PD3.jump n e z d:ℝ)*ind (e.1 = y.val)|) ≤ PD3.radius (PD3.jump n e z) := by
  let a : Point 3 n := ⟨e.1,bonds_mem.mp he⟩
  rw [sum_eq_single a]
  · rw [ind_true (show e.1 = a.val from rfl),mul_one]
    simpa using (Nat.cast_le (α := ℝ)).mpr (PD3.le_radius (PD3.jump n e z) d)
  · intro y _ v
    rw [ind_false (show ¬e.1 = y.val from fun b => v (Subtype.ext b.symm)),mul_zero,abs_zero]
  simp

theorem row_visits (hw : ∀ e ∈ w, e ∈ bonds 3 n) (z : Loc) :
    (∑ y : Point 3 n, |visits n d y.val w z|) ≤ moves n w z := by
  induction w generalizing z with
  | nil => simp [visits,moves]
  | cons t v ih =>
    simp only [visits,moves,Nat.cast_add]
    apply (sum_le_sum (s := univ) (fun y _ => abs_add_le _ _)).trans
    rw [sum_add_distrib]
    exact add_le_add (cross_single d (hw t (by simp)) z)
      (ih (fun e h => hw e (List.mem_cons_of_mem _ h)) _)

theorem cross_step (x y : Point 3 n) (u : Link 3 n) :
    |(PD3.jump n u.val x.val d:ℝ)*ind (u.val.1 = y.val)| ≤
    (ind (x = (bond u).x) + ind (x = (bond u).y)) * ind (u.val = (y.val,d)) := by
  have e : x = (bond u).x ↔ x.val = u.val.1 := Subtype.ext_iff
  have f : x = (bond u).y ↔ x.val = endpoint n u.val := Subtype.ext_iff
  by_cases g : u.val.1 = y.val
  · by_cases b : d = u.val.2
    · have a : u.val = (y.val,d) := Prod.ext g b.symm
      rw [ind_true a,ind_true g,mul_one,mul_one]
      simp only [e,f,ind,PD3.jump,Pi.sub_apply]
      split_ifs <;> norm_num [step,b]
    · rw [ind_true g,mul_one,ind_false (show u.val ≠ (y.val,d) from
        fun h => b (congrArg Prod.snd h.symm)),mul_zero]
      simp only [PD3.jump,Pi.sub_apply]
      split_ifs <;> norm_num [step,b]
  rw [ind_false g,mul_zero,abs_zero]
  exact mul_nonneg (add_nonneg (ind_mem _).1 (ind_mem _).1) (ind_mem _).1


theorem one_bond (y : Point 3 n) (u : Link 3 n) :
    (∑ x : Point 3 n, |(PD3.jump n u.val x.val d:ℝ)*ind (u.val.1 = y.val)|) ≤
    2 * ind (u.val = (y.val,d)) := by
  apply (sum_le_sum (fun x _ => cross_step d x y u)).trans
  rw [← sum_mul,sum_add_distrib]
  have p (a : Point 3 n) : (∑ x, ind (x = a)) = 1 := by
    rw [sum_eq_single a]
    · exact ind_true rfl
    · exact fun _ _ h => ind_false h
    simp
  rw [p,p,one_add_one_eq_two]

theorem col_visits (hw : ∀ e ∈ w, e ∈ bonds 3 n) (y : Point 3 n) :
    (∑ x : Point 3 n, |visits n d y.val w x.val|) ≤ 2*rings (y.val,d) w := by
  induction w with
  | nil => simp [visits,rings]
  | cons t v ih =>
    let u : Link 3 n := ⟨t,hw t (by simp)⟩
    let τ := Equiv.swap (bond u).x (bond u).y
    have e (x : Point 3 n) : Equiv.swap t.1 (endpoint n t) x.val = (τ x).val :=
      (spatial_swap u x).symm
    simp only [visits, e]
    apply (sum_le_sum (s := univ) (fun x _ => abs_add_le _ _)).trans
    rw [sum_add_distrib,Equiv.sum_comp τ (fun x : Point 3 n => |visits n d y.val v x.val|),
      rings,mul_add]
    exact add_le_add (one_bond d y u) (ih fun t h => hw t (List.mem_cons_of_mem _ h))

def selected (s : ℝ) (n : ℕ) (ω : Ω) (S : Finset (Point 3 n)) (y : Point 3 n) :=
  ∑ x ∈ S, visits n d y.val (history s n ω) x.val

theorem selected_le (s : ℝ) (ω : Ω) (U W : Finset (Point 3 n)) (y : Point 3 n) :
    |selected d s n ω U y - selected d s n ω W y| ≤
      4 * rings (y.val,d) (history s n ω) := by
  have e (S : Finset (Point 3 n)) :
      |selected d s n ω S y| ≤ 2*rings (y.val,d) (history s n ω) :=
    (abs_sum_le_sum_abs ..).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => abs_nonneg _)).trans
        (col_visits d (history_support s n ω) y))
  exact (abs_sub ..).trans ((add_le_add (e U) (e W)).trans_eq (by ring))



def mismatch {X : Type} [DecidableEq X] (U W : Finset X) (x : X) :=
  |ind (x ∈ U) - ind (x ∈ W)|

theorem selected_as_sum (s : ℝ) (ω : Ω) (U : Finset (Point 3 n)) (y : Point 3 n) :
    selected d s n ω U y =
    ∑ x : Point 3 n, ind (x ∈ U) * visits n d y.val (history s n ω) x.val := by
  have a : univ.filter (· ∈ U) = U := by ext; simp
  simp only [ind,ite_mul,one_mul,zero_mul,← sum_filter,a,selected]

theorem selected_sum (s : ℝ) (ω : Ω) (U W : Finset (Point 3 n)) :
    (∑ y, |selected d s n ω U y - selected d s n ω W y|) ≤
      ∑ x : Point 3 n, mismatch U W x * (moves n (history s n ω) x.val:ℝ) := by
  simp only [selected_as_sum,← sum_sub_distrib,← sub_mul]
  apply (sum_le_sum (s := univ) (fun y _ => abs_sum_le_sum_abs ..)).trans
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  simp only [abs_mul,← mul_sum,mismatch]
  exact mul_le_mul_of_nonneg_left (row_visits d (history_support s n ω) x.val) (abs_nonneg _)


end CurrentBand
end Gap

end PD3
