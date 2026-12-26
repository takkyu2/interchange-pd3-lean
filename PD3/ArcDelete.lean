module

public import PD3.PowerCut
public import PD3.SpliceCharge

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3

open Toth34.Route Current
namespace Marks
open Current.Moment
variable {X : Type} [Fintype X] [DecidableEq X] {P Q : Finset X} {x y : X}
  (π : Equiv.Perm X) (g : X → ℝ)

def joinDelta (P : Finset X) (x y : X) :=
  if tip π P y = x then
    2 * (tailFlow π P g x)^2 + (tailFlow π P g y)^2 else 0

omit [Fintype X] in
theorem joinDelta_nn (P : Finset X) (x y : X) : 0 ≤ joinDelta π g P x y := by
  unfold joinDelta
  split <;> positivity

theorem arc_change (p : x ∈ P) (h : y ∈ P.erase x) :
    |(tailFlow π (P.erase x) g y)^2 - (tailFlow π P g y)^2| ≤ joinDelta π g P x y := by
  rw [tail_join π (erase_subset x P) h]
  by_cases a : x ∈ inputs π (P.erase x) y
  · rw [two_roots p h a,sum_insert (by simpa using (mem_erase.mp h).1.symm),sum_singleton,
      joinDelta,ite_eq_left (meet_tip p h a),abs_le]
    set u := tailFlow π P g x
    set v := tailFlow π P g y
    constructor <;> linarith only [sq_nonneg (u+v),sq_nonneg (u-v),sq_nonneg u]
  rw [only_root h a,sum_singleton,sub_self,abs_zero]
  exact joinDelta_nn ..

theorem erase_change (p : x ∈ P) :
    |arcSquares π (P.erase x) g - arcSquares π P g| ≤
      (tailFlow π P g x)^2 + ∑ y ∈ P, joinDelta π g P x y := by
  have a := sum_erase_add _ (fun z => tailFlow π P g z ^ 2) p
  rw [arcSquares,arcSquares,← a,← sub_sub,add_comm]
  refine (abs_sub ..).trans (add_le_add ?_ (abs_of_nonneg (sq_nonneg _)).le)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun _ h => arc_change π g p h)).trans ?_)
  exact sum_le_sum_of_subset_of_nonneg (erase_subset ..) fun _ _ _ => joinDelta_nn ..

theorem erase_sum (P : Finset X) :
    ∑ x ∈ P, |arcSquares π (P.erase x) g - arcSquares π P g| ≤
      4 * arcSquares π P g := by
  have t := Splice.tip_perm π P
  have e : ∑ y ∈ P, tailFlow π P g (tip π P y)^2 = arcSquares π P g :=
    by
      have b : P.image (tip π P) = P :=
        eq_of_subset_of_card_le (image_subset_iff.mpr t.1)
          (card_image_of_injOn t.2.1).ge
      rw [← sum_image (f := fun x => tailFlow π P g x ^ 2) t.2.1,b]
      rfl
  refine (sum_le_sum fun _ b => erase_change π g b).trans ?_
  rw [sum_add_distrib,sum_comm (s := P) (t := P) (f := joinDelta π g P)]
  have w (y) (b : y ∈ P) :
      ∑ x ∈ P, joinDelta π g P x y =
        2 * (tailFlow π P g (tip π P y))^2 + (tailFlow π P g y)^2 := by
    rw [sum_eq_single_of_mem _ (tip_pin (pin_live π b))]
    · simp [joinDelta]
    exact fun x _ h => ite_eq_right h.symm
  rw [sum_congr rfl w,sum_add_distrib,← mul_sum,e]
  unfold arcSquares
  exact le_of_eq (by ring)


def eraseRate (d : ℕ) := 4 * ((d:ℝ)+1) * 5^d

theorem eraseRate_pos (d : ℕ) : 0 < eraseRate d := by unfold eraseRate; positivity

omit [Fintype X] in
theorem power_variation (F : Finset X → ℝ) (a : ∀ A, 0 ≤ F A)
    (b : ∑ x ∈ P, |F (P.erase x)-F P| ≤ 4*F P) (d : ℕ) :
    ∑ x ∈ P, |F (P.erase x)^(d+1)-F P^(d+1)| ≤ eraseRate d * F P^(d+1) := by
  have p := a P
  have z (x) (h : x ∈ P) : |F (P.erase x)^(d+1)-F P^(d+1)| ≤
      |F (P.erase x)-F P| * (((d:ℝ)+1)*(5*F P)^d) := by
    have u : |F (P.erase x)-F P| ≤ 4 * F P :=
      (single_le_sum (f := fun x => |F (P.erase x)-F P|) (fun _ _ => abs_nonneg _) h).trans b
    refine (abs_pow_sub_pow_le ..).trans ?_
    rw [abs_of_nonneg (a _),abs_of_nonneg p,Nat.cast_succ,Nat.add_sub_cancel,mul_assoc]
    have t : max (F (P.erase x)) (F P) ≤ 5*F P := max_le
      (by linarith [(abs_le.mp u).2]) (by linarith)
    gcongr
  refine (sum_le_sum z).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right b (by positivity :
    0 ≤ ((d:ℝ)+1)*(5*F P)^d)).trans_eq (by rw [pow_succ,mul_pow,eraseRate]; ring)

theorem erase_scaled (P : Finset X) {v : ℝ} (p : 0 < v) (d : ℕ) :
    ∑ x ∈ P, |(arcSquares π (P.erase x) g/v)^(d+1) - (arcSquares π P g/v)^(d+1)| ≤
      eraseRate d * (arcSquares π P g/v)^(d+1) := by
  have u := power_variation (P := P) (fun A => arcSquares π A g)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (erase_sum π g P) d
  simp only [div_pow,← sub_div,abs_div,abs_of_pos (pow_pos p (d+1)),← sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right u (by positivity)

end Marks

end PD3
