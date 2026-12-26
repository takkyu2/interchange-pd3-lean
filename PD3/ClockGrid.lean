module

public import PD3.ClockError

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks Marks Gap Gap.Wind VectorOrder
variable {s η K : ℝ} {n r k m j : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {y : I → Point 3 n}

open Toth34.Route Current Splice
variable {X : Type} [Fintype X] [DecidableEq X] {π : Equiv.Perm X} {x : I → X}
  {i : I} {t u : ℕ}

variable {z w : X} {M G l : ℕ}

def gridAt (π : Equiv.Perm X) (z : X) (M j : ℕ) := min (j*M) (orbitIn univ π z).card

def gridError (π : Equiv.Perm X) (z : X) (M G : ℕ) (x : I → X) :=
  ∑ j ∈ range (G+2), |paid π (clockErr x) z (gridAt π z M j)|

omit [DecidableEq X] [DecidableEq I] in
theorem grid_nn (π : Equiv.Perm X) (z : X) (M G : ℕ) (x : I → X) :
    0 ≤ gridError π z M G x := sum_nonneg fun _ _ => abs_nonneg _

theorem grid_avg [Nonempty I] [Nonempty X] (π : Equiv.Perm X) (z : X) (M G : ℕ) :
    (batch I X).E (gridError π z M G) ≤ (G+2:ℝ) * noise (Fintype.card I) := by
  unfold gridError
  rw [Law.sum _ (range (G+2)) (fun j x => |paid π (clockErr x) z (gridAt π z M j)|)]
  refine (sum_le_sum (g := fun _ => noise (Fintype.card I)) (fun j _ =>
    clock_average (π := π) (z := z) (t := gridAt π z M j) (min_le_right ..))).trans_eq ?_
  simp

omit [DecidableEq X] [DecidableEq I] in
theorem clock_order (π : Equiv.Perm X) (x : I → X) (z : X) (e : t ≤ u) :
    paid π (clockErr x) z t + t / vol X ≤ paid π (clockErr x) z u + u / vol X := by
  have f (l : ℕ) : paid π (clockErr x) z l + l / vol X =
      ∑ j ∈ range l, density x (π^[j] z) := by
    simp only [paid,clockErr,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
      mul_one_div,sub_add_cancel]
  rw [f,f]
  exact sum_le_sum_of_subset_of_nonneg (range_mono e) (fun _ _ _ => density_nn ..)

omit [DecidableEq X] [DecidableEq I] in
theorem clock_grid (h : Fintype.card X ≤ G*M) (p : 0 < M)
    (a : t ≤ (orbitIn univ π z).card) (x : I → X) :
    |paid π (clockErr x) z t| ≤ gridError π z M G x + M / vol X := by
  let l := t / M
  have b : l * M ≤ t := Nat.div_mul_le_self ..
  have c : l ≤ G :=
    Nat.le_of_mul_le_mul_right (b.trans (a.trans ((card_le_univ _).trans h))) p
  have d : t ≤ (l+1)*M := (Nat.lt_mul_div_succ t p).le.trans_eq (mul_comm ..)
  have w (j : ℕ) (r : j ≤ G+1) : |paid π (clockErr x) z (gridAt π z M j)| ≤
      gridError π z M G x := single_le_sum
    (f := fun i => |paid π (clockErr x) z (gridAt π z M i)|)
    (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le r))
  have α : gridAt π z M l = l*M := min_eq_left (b.trans a)
  have β : t ≤ gridAt π z M (l+1) := le_min d a
  have γ : gridAt π z M (l+1) ≤ l*M+M := (min_le_left ..).trans_eq (add_mul l 1 M |>.trans
    (congrArg _ (one_mul M)))
  have v : 0 ≤ vol X := Nat.cast_nonneg _
  have r : (t:ℝ) / vol X ≤ gridAt π z M l / vol X + M / vol X := by
    rw [α,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by simpa [add_mul] using d :
      t ≤ l*M+M)) v
  have s : (gridAt π z M (l+1):ℝ) / vol X ≤ t / vol X + M / vol X := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast γ.trans (Nat.add_le_add_right b M)) v
  rw [abs_le]
  exact ⟨by linarith only [r,clock_order π x z (α.trans_le b),(abs_le.mp (w l (by omega))).1],
    by linarith only [s,clock_order π x z β,(abs_le.mp (w (l+1) (by omega))).2]⟩


omit [DecidableEq I] in
theorem clock_any (h : Fintype.card X ≤ G*M) (p : 0 < M)
    (e : w ∈ orbitIn univ π z)
    (a : t ≤ (orbitIn univ π z).card) (x : I → X) :
    |paid π (clockErr x) w t| ≤ 3 * (gridError π z M G x + M / vol X) := by
  let L := (orbitIn univ π z).card
  rw [← strip_lap] at e
  obtain ⟨j,hj,rfl⟩ := mem_image.mp e
  have b : j ≤ L := (mem_range.mp hj).le
  have r := abs_le.mp (clock_grid h p b x)
  have u := paid_append π (clockErr x) z j t
  rw [abs_le]
  by_cases d : j+t ≤ L
  · have v := abs_le.mp (clock_grid h p d x)
    constructor <;> linarith only [u,r.1,r.2,v.1,v.2]
  have l : j+t-L ≤ L := by change t ≤ L at a; omega
  have q := abs_le.mp (clock_grid h p l x)
  have k := abs_le.mp (clock_grid h p (le_refl L) x)
  have y := paid_append π (clockErr x) z L (j+t-L)
  have o : π^[L] z = z := first_lap π.injective (fun i _ => mem_univ (π i)) (mem_univ z)
  rw [Nat.add_sub_of_le (le_of_not_ge d),o] at y
  constructor <;> linarith only [u,y,r.1,r.2,k.1,k.2,q.1,q.2]


end ArcRoot

end PD3
