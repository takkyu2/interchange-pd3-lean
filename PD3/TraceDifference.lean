module

public import PD3.Resolvent

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}
namespace Damped

variable {A : Finset S} {r : ℝ}


omit [DecidableEq S] in
theorem expectation_cs (c : Wiring S G) (p : G → Law Bool)
    (f k : S → S → ℝ) :
    ((joint p).E (fun w => ∑ z, row c f w z * row c k w z))^2 ≤
    freshEnergy c p f * freshEnergy c p k := by
  let m := fun w => Real.sqrt ((joint p).mass w)
  let F := fun (g : S → S → ℝ) (v : S × (G → Bool)) => m v.2 * row c g v.2 v.1
  have e (g t) : (∑ v, F g v * F t v) =
      (joint p).E (fun w => ∑ z, row c g w z * row c t w z) := by
    rw [Fintype.sum_prod_type,Law.sum]
    apply sum_congr rfl
    intro z _
    refine sum_congr rfl fun w _ => ?_
    simp only [F,m]
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt ((joint p).nonneg w)]
  have u (g) : (∑ v, F g v ^ 2) = freshEnergy c p g := by
    simp only [sq,e,Law.sum,freshEnergy]
  rw [← e,← u,← u]
  exact sum_mul_sq_le_sq_mul_sq ..

def traceWith (c : Wiring S G) (p : G → Law Bool) (g H : S → S → ℝ) :=
  (joint p).E fun w => ∑ x, row c g w x * H (c.perm w x) x

omit [DecidableEq S] in
theorem shift (g H : S → S → ℝ) (u : S → ℝ)
    (h : ∀ x, (joint p).E (fun w => H x ((c.perm w).symm x)) =
      (joint p).E (fun w => H (c.perm w x) x)) :
    traceWith c p (correct g u) H = traceWith c p g H := by
  have f (w : G → Bool) :
      (∑ x, u (c.perm w x) * H (c.perm w x) x) =
        ∑ y, u y * H y ((c.perm w).symm y) := by
    rw [← Equiv.sum_comp (c.perm w) (fun y => u y * H y ((c.perm w).symm y))]
    simp
  simp only [traceWith,row,correct,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,f,
    Law.sub,Law.add,Law.sum,Law.const_mul,h,add_sub_cancel_right]

def delay (c : Wiring S G) (p : G → Law Bool) (P A : Finset S) (r : ℝ) (y x : S) :=
  entry c p P y x - kernel c p P A r y x

theorem shift_delay (h : Grounded c p P) (a : 0 ≤ r) (A : Finset S)
    (g : S → S → ℝ) (u : S → ℝ) :
    traceWith c p (correct g u) (delay c p P A r) = traceWith c p g (delay c p P A r) := by
  apply shift
  intro x
  simp only [delay,Law.sub,diag_out h,diag_in h,commuting h a]

theorem centered_delay (h : Grounded c p P) (a : 0 ≤ r) (A : Finset S) (g : S → S → ℝ) :
    traceWith c p g (delay c p P A r) ^ 2 ≤
      energy c p P g * freshEnergy c p
        (fun x y => delay c p P A r y x - delay c p P A r x x) := by
  let f := correct g (potential c p P g)
  let H := delay c p P A r
  have e (x) : (joint p).E (fun w => row c f w x) * H x x = 0 := by
    by_cases t : x ∈ P
    · simp [H,delay,entry_pin h t,opposite h a A _ t]
    rw [show (joint p).E (fun w => row c f w x) = 0 from centered h g x t,zero_mul]
  have b : (joint p).E (fun w => ∑ x,
      row c f w x * row c (fun x y => H y x - H x x) w x) = traceWith c p f H := by
    simp only [row,traceWith,mul_sub,Law.sum,Law.sub,Law.mul_const]
    exact sum_congr rfl fun x _ => sub_eq_self.mpr (e x)
  rw [← shift_delay h a A g (potential c p P g),← b]
  exact expectation_cs c p f _

end Damped


end Current

end PD3
