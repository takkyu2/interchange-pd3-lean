module

public import PD3.PeriodFlow
public import Toth34.LocalBound

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Real
namespace Gap
namespace Leg
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  {G : Ground X} (S : Schedule I X) (w : I → Bool) {q s : ℝ} (p : I → Law Bool)

def double (w : I → Bool) (i : I) := 2*ind (w i = true)

omit [Fintype I] [Fintype X] in
theorem ignored (i : I) (l : List I) (hi : i ∉ l) (f : X → ℝ) (x : X) :
    Ignores i (fun w => grow S.edge (double w) l f x) := by
  intro w b
  dsimp only
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨hn,hl⟩ := not_or.mp (mt List.mem_cons.mpr hi)
    have e := funext (fun y => ih hl y)
    rw [grow.cons,grow.cons,e]
    simp [double,Ne.symm hn]

omit [Fintype X] in
theorem anneal (h : ∀ i, (p i).mass true = q) (l : List I) (hn : l.Nodup)
    (f : X → ℝ) (x : X) :
    (joint p).E (fun w => grow S.edge (double w) l f x) =
      grow S.edge (fun _ => 2*q) l f x := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    by_cases e : (S.edge i).Touch x
    case neg => simp [Bond.boost,e,ih hl]
    have r (w : I → Bool) : refresh p i (fun z => double z i) w = 2*q := by
      simp [refresh,double,Law.E,ind,h,mul_comm]
    simp only [grow.cons,Bond.boost,ite_eq_left e,Law.add]
    rw [ignore_mul p i _ (ignored S i l hi f _)]
    simp_rw [r,Law.const_mul,ih hl]

def jump (z : I × X) := ind ((S.edge z.1).Touch z.2 ∧ w z.1 = true)

def count : List I → X → ℝ
  | [], _ => 0
  | i::l, x => jump S w (i,x) + count l (S.circuit.action w i x)

omit [Fintype X] in
theorem count_pos (l : List I) (x : X) : 0 ≤ count S w l x := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons i l ih => exact add_nonneg (ind_mem _).1 (ih _)

end Leg
end Gap

open Toth34 Toth34.Readers Toth34.Route Real
namespace Gap
namespace Leg
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  {G : Ground X} (S : Schedule I X) (w : I → Bool) {q s : ℝ} (p : I → Law Bool)

omit [Fintype X] in
theorem dominates (l : List I) (x : X) :
    exp (count S w l x / 2) ≤ grow S.edge (double w) l (fun _ => 1) x := by
  induction l generalizing x with
  | nil => simp [count]
  | cons i l ih =>
    have a : 0 ≤ grow S.edge (double w) l (fun _ => 1) x := (exp_pos _).le.trans (ih x)
    have k : 0 ≤ double w i := mul_nonneg (by norm_num) (ind_mem _).1
    have h := (S.edge i).boost_ge k
      (fun y => (exp_pos _).le.trans (ih y)) x
    rw [count,grow.cons]
    by_cases u : w i = true
    case neg =>
      simp [jump,u,Circuit.action]
      exact (ih x).trans h
    by_cases b : (S.edge i).Touch x
    case neg =>
      have y : S.circuit.action w i x = x := by
        simp [Circuit.action,u,show S.circuit.edge = S.edge from rfl,
          Equiv.swap_apply_of_ne_of_ne (not_or.mp b).1 (not_or.mp b).2]
      rw [y,show jump S w (i,x) = 0 from ind_false fun v => b v.1,zero_add]
      exact (ih x).trans h
    have g : exp (1/2) ≤ 2 := by
      rw [← neg_neg (1/2:ℝ),exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith [add_one_le_exp (-(1/2:ℝ))]
    rw [show jump S w (i,x) = 1 from ind_true ⟨b,u⟩,add_div,exp_add]
    simp only [Circuit.action,ite_eq_left u,show S.circuit.edge = S.edge from rfl,
      Bond.boost,ite_eq_left b,double,ind_true u,mul_one]
    exact (mul_le_mul g (ih _) (exp_pos _).le (by norm_num)).trans (le_add_of_nonneg_left a)

omit [Fintype X] in
theorem exponential (u : ∀ i, (p i).mass true = q) (a : 0 ≤ q) (b : q ≤ 1/128)
    (L : List (List I)) (v : ∀ l ∈ L, G.Sweep S.edge l) (o : S.order = L.flatten)
    (k : L.length*q ≤ s) (x : X) :
    (joint p).E (fun w => exp (count S w S.order x / 2)) ≤ exp (64*s) := by
  refine ((joint p).mono fun w => dominates S w S.order x).trans ?_
  rw [anneal S p u _ S.nodup,o]
  have m (y) : 1 ≤ G.weight x 0 y := by
    rw [Ground.weight,one_le_exp_iff,Nat.cast_zero,sub_zero]
    positivity
  refine (grow.mono (fun _ => by positivity) _ m x).trans ((Ground.growth a b L v x 0 x).trans ?_)
  rw [Ground.weight,G.self,Nat.cast_zero,sub_zero,zero_div,exp_zero,mul_one,exp_le_exp]
  linarith only [k]

end Leg
end Gap

open Toth34 Toth34.Readers Toth34.Route Real
namespace Gap
namespace Leg
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  {G : Ground X} (S : Schedule I X) (w : I → Bool) {q s : ℝ} (p : I → Law Bool)
open Current Current.PeriodFlow

def factor (r : ℕ) := 2^r * (r.factorial:ℝ)

theorem power_le {x : ℝ} (v : 0 ≤ x) (r : ℕ) : x^r ≤ factor r * exp (x/2) := by
  have h := pow_div_factorial_le_exp (x/2) (by positivity) r
  rw [div_le_iff₀ (by positivity),mul_comm] at h
  calc
    _ = (2:ℝ)^r * (x/2)^r := by rw [← mul_pow,mul_div_cancel₀ _ (by norm_num)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_assoc ..).symm

omit [Fintype X] in
theorem moment (u : ∀ i, (p i).mass true = q) (a : 0 ≤ q) (b : q ≤ 1/128)
    (L : List (List I)) (v : ∀ l ∈ L, G.Sweep S.edge l) (o : S.order = L.flatten)
    (k : L.length*q ≤ s) (x : X) (r : ℕ) :
    (joint p).E (fun w => count S w S.order x ^ r) ≤ factor r * exp (64*s) := by
  refine ((joint p).mono fun w => power_le (count_pos S w S.order x) r).trans ?_
  rw [Law.const_mul]
  exact mul_le_mul_of_nonneg_left (exponential S p u a b L v o k x) (by unfold factor; positivity)

omit [Fintype X] in
theorem trace_jump (j : ℕ) (i : I) (x : X) :
    (∑ k ∈ range j, jump S w ((wire S w)^[k] (i,x))) =
      count S w (trace S.circuit.next i j) x := by
  induction j generalizing i x with
  | zero => simp [count]
  | succ j ih =>
    rw [sum_range_succ',trace_cons,count,add_comm]
    simp only [iterate_zero_apply,iterate_succ_apply,wire,Circuit.perm_mk]
    exact congrArg (jump S w (i,x) + ·) (ih _ _)

omit [Fintype X] in
theorem block_jump (x : X) : block S w (jump S w) x = count S w S.order x := by
  rw [block,trace_jump]
  exact congrArg (fun l => count S w l x) S.first_tour

end Leg
end Gap

open Toth34 Toth34.Readers Toth34.Route Real
namespace Gap
namespace Leg
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  {G : Ground X} (S : Schedule I X) (w : I → Bool) {q s : ℝ} (p : I → Law Bool)
open Current Current.PeriodFlow

theorem live (z : I × X) : Live (wire S w) (PeriodFlow.pins S (univ : Finset X)) z := by
  obtain ⟨i,x,h⟩ : ∃ i : I, ∃ x : X, S.circuit.perm w z = (i,x) := ⟨_,_,rfl⟩
  obtain ⟨j,_,e⟩ := S.circuit.reaches i S.circuit.first
  refine ⟨j,?_⟩
  rw [wire,h,S.follow]
  exact (in_face ..).mpr ⟨e,mem_univ _⟩

theorem empty : internal (wire S w) (PeriodFlow.pins S (univ : Finset X)) = ∅ := by
  refine eq_empty_of_forall_notMem fun Z u => ?_
  obtain ⟨h,k⟩ := internal_iff.mp u
  obtain ⟨z,v⟩ := k.2.1
  exact mem_dead.mp (h v) (live S w z)

theorem short (F : I × X → ℝ) (x : X) :
    tailFlow (wire S w) (PeriodFlow.pins S univ) F (t₀ S,x) = block S w F x :=
  (block_arc S w F (mem_univ x)).trans (tail_pin (mem_univ _) _)

end Leg
end Gap

end PD3
