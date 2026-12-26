module

public import PD3.ResolEdge

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3



open Toth34 Toth34.Readers Toth34.Route
namespace Current
namespace Resol
open Damped
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {P A : Finset S} {x y z : S} {r t a b : ℝ}

variable {B C D : ℝ} {η : S → S → ℝ} {f : S → S → S → ℝ}

def total (c : Wiring S G) (p : G → Law Bool) (g : S → S → ℝ) :=
  ∑ x, (joint p).E fun w => g x (c.perm w x)

omit [DecidableEq S] in
theorem total_jump (c : Wiring S G) (p : G → Law Bool) (a r : ℝ) (A : Finset S)
    (U : S → S → ℝ) :
    total c p (fun x y => jump a r A (U x) (U y)) =
      r * ∑ z ∈ A, dissipation c p (fun x => reg a (U x z)) := by
  simp only [total,jump,Law.const_mul,Law.sum,← mul_sum,dissipation]
  rw [sum_comm]

omit [DecidableEq S] in
theorem total_ind (c : Wiring S G) (p : G → Law Bool) (A : Finset S) :
    total c p (fun x _ => ind (x ∈ A)) = A.card ∧
    total c p (fun _ y => ind (y ∈ A)) = A.card := by
  have i : (∑ x, ind (x ∈ A)) = A.card := by
    rw [← sum_subset (subset_univ A) (fun _ _ b => ind_false b)]
    rw [sum_congr rfl (fun _ t => ind_true t)]
    simp
  exact ⟨by simpa only [total,Law.const] using i,(doubly c p _).trans i⟩

def budget (A : Finset S) (r B C D L : ℝ) :=
  (64*B^2*r*L + 8*(C*D)^2 + 4*(r*B)^2) * A.card

theorem total_meter {L : ℝ} (h : Grounded c p P) (m : 0 ≤ r) (d : 0 < a)
    (l : ∀ z ∈ A, grad a (kernel c p P A r z z) ≤ L) (B C D : ℝ) :
    total c p (meter c p P A a r B C D) ≤ budget A r B C D L := by
  have u := total_jump c p a r A (right c p P A r)
  have v := total_jump c p a r A (left c p P A r)
  have o : (∑ z ∈ A, dissipation c p (fun x => reg a (right c p P A r x z))) ≤
      A.card * L := (sum_le_sum fun z t => (entropy_col h m A z d).trans (l z t)).trans_eq
        (by simp)
  have q : (∑ z ∈ A, dissipation c p (fun x => reg a (left c p P A r x z))) ≤
      A.card * L := (sum_le_sum fun z t => (entropy_row h m A z d).trans (l z t)).trans_eq
        (by simp)
  have j := total_ind c p A
  have i (x y : S) : jump a r A (left c p P A r y) (left c p P A r x) =
      jump a r A (left c p P A r x) (left c p P A r y) := by
    unfold jump
    exact congrArg _ (sum_congr rfl fun _ _ => sub_sq_comm ..)
  simp only [total,meter,toll,i,Law.add,Law.const_mul,sum_add_distrib,← mul_sum] at u v j ⊢
  rw [u,v,j.1,j.2]
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left (add_le_add o q)
    (show 0 ≤ B^2*r by positivity)]

variable {L : ℝ} (h : Grounded c p P) (m : 0 ≤ r) (d : 0 < a)
    (cc : 0 ≤ C) (bb : 0 ≤ B)
    (l : ∀ z ∈ A, grad a (kernel c p P A r z z) ≤ L)
    (e : ∀ w, 0 < (joint p).mass w → ∀ x, enough c p P A a r B C D η f x (c.perm w x))
include h m d cc bb l e

theorem anchor_energy :
    dissipation c p (anchor c p P A r η) ≤ 2 * budget A r B C D L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_meter h m d l B C D)
    (show (0:ℝ) ≤ 2 by norm_num))
  rw [total,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← Law.const_mul]
  apply Law.mono_on
  intro w t
  have i := edge h m d cc bb (e w t x)
  rw [sub_sq_comm]
  apply (split_sq _ _ (link c p P A r x (c.perm w x) (f x (c.perm w x)))).trans
  linarith only [i]

def errorLink (c : Wiring S G) (p : G → Law Bool) (P A : Finset S) (r : ℝ)
    (η : S → S → ℝ) (f : S → S → S → ℝ) (x y : S) :=
  link c p P A r x y (f x y) - anchor c p P A r η x

theorem error_energy :
    freshEnergy c p (errorLink c p P A r η f) ≤ budget A r B C D L := by
  apply le_trans _ (total_meter h m d l B C D)
  refine sum_le_sum fun x _ => Law.mono_on _ fun w t => ?_
  unfold row errorLink
  rw [sub_sq_comm]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (edge h m d cc bb (e w t x))


theorem slope_bound (g k u : S → S → ℝ)
    (q : ∀ w, 0 < (joint p).mass w → ∀ x z, z ∈ A →
      k x (c.perm w x) - (u z (c.perm w x) - u z x) =
      g x (c.perm w x) * f x (c.perm w x) z)
    {M : ℝ} (n : 0 ≤ M)
    (dual : (∑ x, drift c p g x * anchor c p P A r η x)^2 ≤
      M * dissipation c p (anchor c p P A r η)) :
    slope c p P A r k ^ 2 ≤ 2 * (freshEnergy c p g + 2*M) * budget A r B C D L := by
  have w := dual.trans (mul_le_mul_of_nonneg_left (anchor_energy h m d cc bb l e) n)
  have nn : 0 ≤ freshEnergy c p g := sum_nonneg fun x _ =>
    (joint p).nonneg_E fun _ => sq_nonneg _
  have v := (expectation_cs c p g (errorLink c p P A r η f)).trans
    (mul_le_mul_of_nonneg_left (error_energy h m d cc bb l e) nn)
  have i : slope c p P A r k - (∑ x, drift c p g x * anchor c p P A r η x) =
      (joint p).E fun w => ∑ x, row c g w x * row c (errorLink c p P A r η f) w x := by
    rw [through g f k u q h m]
    simp only [drift,row,errorLink,mul_sub,Law.sum,Law.sub,Law.mul_const,sum_sub_distrib]
  rw [← i] at v
  linarith only [w,v,sq_nonneg (slope c p P A r k -
    2 * (∑ x, drift c p g x * anchor c p P A r η x))]

end Resol
end Current

end PD3
