module

public import PD3.HarmonicHuber
public import Toth34.Observe

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Pool

open Toth34 Toth34.Readers
variable {Ω A B C : Type} [Fintype Ω] (P : Law Ω) {F : Ω → A} {G : Ω → B}
  {H : Ω → C} {f g : Ω → ℝ} {x y : Ω} {a b t : ℝ}

def Refines (G : Ω → B) (F : Ω → A) := ∀ ⦃x y⦄, G x = G y → F x = F y

omit [Fintype Ω] in
theorem refine_trans (u : Refines H G) (v : Refines G F) : Refines H F :=
  fun _ _ h => v (u h)

def avg (F : Ω → A) (f : Ω → ℝ) (x : Ω) := P.cond F x f

theorem avg_local (F : Ω → A) (f : Ω → ℝ) : Refines F (avg P F f) := by
  intro x y h
  simp only [avg,Law.cond,h]

theorem avg_mono (F : Ω → A) (x : Ω)
    (h : ∀ y, 0 < P.mass y → F y = F x → f y ≤ g y) :
    avg P F f x ≤ avg P F g x := by
  apply div_le_div_of_nonneg_right _ (P.prob_mem _).1
  refine P.mono_on fun y hy => ?_
  by_cases e : F y = F x
  · simpa [e] using h y hy e
  simp [e]

theorem avg_congr (F : Ω → A) (x : Ω) (h : ∀ y, 0 < P.mass y → F y = F x → f y = g y) :
    avg P F f x = avg P F g x :=
  le_antisymm (avg_mono P F x fun y hy e => (h y hy e).le)
    (avg_mono P F x fun y hy e => (h y hy e).ge)

theorem avg_pull (h : Refines F g) (f : Ω → ℝ) (x : Ω) :
    avg P F (fun y => g y * f y) x = g x * avg P F f x := by
  refine Eq.trans ?_ (P.cond_mul F x (g x) f)
  exact P.cond_congr F x fun y e => congrArg (· * f y) (h e)

theorem pull (h : Refines F g) (f : Ω → ℝ) :
    P.E (fun x => g x * avg P F f x) = P.E (fun x => g x * f x) := by
  simp_rw [← avg_pull P h]
  exact P.total _ _

theorem avg_sub (F : Ω → A) (f g : Ω → ℝ) :
    avg P F (fun y => f y-g y) = fun x => avg P F f x - avg P F g x :=
  funext fun x => P.cond_sub F x f g

theorem avg_total (F : Ω → A) (f : Ω → ℝ) :
    P.E (avg P F f) = P.E f := P.total F f

theorem avg_unit (F : Ω → A) (h : 0 < P.mass x) (a : ℝ) :
    avg P F (fun _ => a) x = a := P.cond_const F h a

theorem avg_abs (F : Ω → A) (f : Ω → ℝ) (x : Ω) :
    |avg P F f x| ≤ avg P F (fun y => |f y|) x := by
  apply abs_le.mpr
  refine ⟨neg_le.mp ?_,avg_mono P F x fun y _ _ => le_abs_self _⟩
  rw [← neg_one_mul,avg,← P.cond_mul]
  exact avg_mono P F x (f := fun y => -1*f y) (g := fun y => |f y|) fun y _ _ => by
    rw [neg_one_mul]; exact neg_le_abs _

theorem avg_contract (F : Ω → A) (f : Ω → ℝ) :
    P.E (fun x => |avg P F f x|) ≤ P.E (fun x => |f x|) :=
  (P.mono (avg_abs P F f)).trans_eq (avg_total P F _)

theorem avg_square (F : Ω → A) (f : Ω → ℝ) (h : 0 < P.mass x) :
    (avg P F f x)^2 ≤ avg P F (fun y => (f y)^2) x := by
  let a := avg P F f x
  have w := avg_mono P F x (f := fun y => 2*a*f y-a^2) (g := fun y => (f y)^2)
    fun y _ _ => by nlinarith only [sq_nonneg (f y-a)]
  simp only [avg_sub,avg_unit P F h] at w
  change P.cond F x _ - _ ≤ _ at w
  rw [P.cond_mul] at w
  change 2*a*a-a^2 ≤ _ at w
  exact le_trans (by change a^2 ≤ _; linarith) w

theorem exp_square (f : Ω → ℝ) :
    (P.E f)^2 ≤ P.E (fun x => (f x)^2) := by
  have g := P.mono (f := fun x => 2*P.E f*f x-(P.E f)^2) (g := fun x => (f x)^2)
    fun x => by nlinarith only [sq_nonneg (f x-P.E f)]
  rw [Law.sub,Law.const_mul,Law.const] at g
  linarith only [g]

theorem exp_abs (f : Ω → ℝ) : |P.E f| ≤ P.E (fun x => |f x|) := by
  refine abs_le.mpr ⟨neg_le.mp ?_,P.mono (fun _ => le_abs_self _)⟩
  rw [← Law.neg]
  exact P.mono fun _ => neg_le_abs _

theorem exp_rms (f : Ω → ℝ) :
    P.E (fun x => |f x|) ^ 2 ≤ P.E (fun x => (f x)^2) := by
  simpa only [sq_abs] using exp_square P (fun x => |f x|)

def score (F : Ω → A) (f : Ω → ℝ) := P.E (fun x => avg P F f x ^ 2)

theorem score_le (F : Ω → A) (f : Ω → ℝ) :
    score P F f ≤ P.E (fun x => f x ^ 2) :=
  (P.mono_on fun _ h => avg_square P F f h).trans_eq (avg_total P F _)

theorem pythagoras (h : Refines G F) (f : Ω → ℝ) :
    P.E (fun x => (avg P G f x - avg P F f x)^2) = score P G f - score P F f := by
  let b := avg P F f
  have t : P.E (fun x => b x * avg P G f x) = P.E (fun x => b x^2) := by
    simp_rw [sq]
    exact (pull P (refine_trans h (avg_local P F f)) f).trans (pull P (avg_local P F f) f).symm
  have k (x) : (avg P G f x - avg P F f x)^2 =
      (avg P G f x)^2 + (b x)^2 - 2 * (b x * avg P G f x) := by unfold b;ring
  simp_rw [k,Law.sub,Law.add,Law.const_mul,t]
  unfold score b
  ring

end Gap.Pool

end PD3
