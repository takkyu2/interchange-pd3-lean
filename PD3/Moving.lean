module

public import PD3.Spanning

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Moving

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j k r R : ℕ} (C : Chart 3 N G)


def box (r : ℕ) := cube (0 : Coord 3) r

theorem box_card (r : ℕ) : (box r).card = (2*r+1)^3 := cube_card ..

theorem box_has (r : ℕ) : (box r).Nonempty :=
  ⟨0,in_cube.mpr (Close.refl _ _)⟩

theorem box_close {v : Coord 3} (h : v ∈ box r) (u : Coord 3) : Close r u (u+v) := by
  simpa [add_comm v] using (in_cube.mp h).translate u

omit [DecidableEq X] in
theorem box_inj (n : 2*r < N) (u : Coord 3) :
    Set.InjOn (fun v => C.proj (u+v)) (↑(box r) : Set (Coord 3)) := by
  intro a ha b hb e
  exact add_left_cancel (C.short (by omega)
    ((box_close ha u).symm.tri (box_close hb u)) e)

def smooth (f : X → ℝ) (r : ℕ) (u : Coord 3) :=
  Grid.avg (box r) fun v => f (C.proj (u+v))

omit [DecidableEq X] in
theorem smooth_zero (f : X → ℝ) (u : Coord 3) : smooth C f 0 u = f (C.proj u) := by
  have h : box 0 = {0} := by
    ext v
    simp [box,Close,funext_iff]
  simp [smooth,Grid.avg,h]

variable {u z : Coord 3}

theorem edges (f : X → ℝ) (n : 2*r < N) (e : Close k z u)
    (w : k + r ≤ R) (i : Fin 3) :
    ∑ v ∈ box r, (f (C.proj (u+v)) - f (C.proj (bump u i 1 + v)))^2 ≤
      charge G ∅ f (C.proj z) R := by
  choose b hb using (fun v => C.edge (u+v) i)
  have l : Set.InjOn b ↑(box r) := by
    intro a ha t ht m
    apply box_inj C n u ha ht
    exact (hb a).2.1.symm.trans ((congrArg Bond.x m).trans (hb t).2.1)
  let g := fun d : Bond X => ind (G.dist (C.proj z) d.x ≤ R) * d.cost ∅ f
  have s : (box r).image b ⊆ G.edges :=
    image_subset_iff.mpr fun v _ => (hb v).1
  have d := sum_le_sum_of_subset_of_nonneg (f := g) s
    (fun a _ _ => mul_nonneg (ind_mem _).1 (a.cost_nonneg _ _))
  rw [sum_image l] at d
  refine le_trans (le_of_eq ?_) d
  apply sum_congr rfl
  intro v hv
  have p := C.project (e.extend (box_close hv u) w)
  simp [g,Bond.cost,(hb v).2.1,(hb v).2.2,ind_true p,bump_add]

theorem smooth_diff (f : X → ℝ) (n : 2*r < N) (e : Close k z u)
    (w : k + r ≤ R) (i : Fin 3) :
    |smooth C f r u - smooth C f r (bump u i 1)| ≤
      Real.sqrt (charge G ∅ f (C.proj z) R / (box r).card) := by
  apply Real.abs_le_sqrt
  have a := edges C f n e w i
  have y := sum_mul_sq_le_sq_mul_sq (box r) (fun _ => (1:ℝ))
    (fun v => f (C.proj (u+v)) - f (C.proj (bump u i 1+v)))
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at y
  have p : 0 < ((box r).card:ℝ) := by exact_mod_cast card_pos.mpr (box_has r)
  rw [smooth,smooth,Grid.avg,Grid.avg,← sub_div,← sum_sub_distrib,div_pow,
    div_le_div_iff₀ (by positivity) p]
  refine (mul_le_mul_of_nonneg_right (y.trans (mul_le_mul_of_nonneg_left a p.le)) p.le).trans_eq ?_
  ring

theorem shift_diff (f : X → ℝ) (n : 2*r < N) (e : Close k z u)
    (w : k + r ≤ R) :
    |smooth C f r z - smooth C f r u| ≤
      3*(k*Real.sqrt (charge G ∅ f (C.proj z) R / (box r).card)) := by
  have h : Gradient (Close k z) (smooth C f r)
      (Real.sqrt (charge G ∅ f (C.proj z) R / (box r).card)) :=
    fun _ i hx _ => smooth_diff C f n hx w i
  simpa using h.rect (Real.sqrt_nonneg _) e (fun _ m => m.inside (Close.refl _ _) e)

def twice (f : X → ℝ) (r k : ℕ) (u : Coord 3) :=
  Grid.avg (box k) (fun v => smooth C f r (u+v))

omit [DecidableEq X] in
theorem commute (f : X → ℝ) (r k : ℕ) (u : Coord 3) :
    twice C f r k u = twice C f k r u := by
  simp only [twice,smooth,Grid.avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm,mul_right_comm]
  congr 2
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  rw [add_right_comm]

theorem shift_avg (f : X → ℝ) (n : 2*r < N) (w : k + r ≤ R) (u : Coord 3) :
    |smooth C f r u - twice C f r k u| ≤
      3*(k*Real.sqrt (charge G ∅ f (C.proj u) R / (box r).card)) := by
  exact Grid.avg_bound (box_has _) fun _ hv => shift_diff C f n (box_close hv u) w

theorem scale_bound {a e : ℝ} (p : 0 ≤ e) (s : j ≤ 2*r+1) (t : k ≤ 2*j)
    (h : |a| ≤ 3*(k*Real.sqrt (e / (box r).card))) :
    j*a^2 ≤ 36*e := by
  have q : (j:ℝ)^3 ≤ (box r).card := by
    rw [box_card]
    exact_mod_cast Nat.pow_le_pow_left s 3
  have w : 0 < ((box r).card:ℝ) := by exact_mod_cast card_pos.mpr (box_has r)
  have m := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at m
  have d : (k:ℝ)^2 ≤ (2*(j:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast t) 2
  refine (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ (j:ℝ))).trans ?_
  calc
    _ = (9*j*(k:ℝ)^2)* (e / (box r).card) := by ring
    _ ≤ (36*(box r).card) * (e / (box r).card) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [q,mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) j)]
    _ = _ := by field_simp

theorem consecutive (f : X → ℝ) (n : 2*(2*r+1) < N) (u : Coord 3) :
    ((r:ℝ)+1)*(smooth C f r u - smooth C f (2*r+1) u)^2 ≤
      144*charge G ∅ f (C.proj u) (3*(r+1)) := by
  let E := charge G ∅ f (C.proj u) (3*(r+1))
  have e : 0 ≤ E := charge_nonneg ..
  have a := shift_avg C f (show 2*r < N by omega)
    (show (2*r+1)+r ≤ 3*(r+1) by omega) u
  have b := shift_avg C f n (show r+(2*r+1) ≤ 3*(r+1) by omega) u
  rw [commute C f (2*r+1)] at b
  have v := scale_bound e (j := r+1) (by omega) (by omega) a
  have w := scale_bound e (j := r+1) (by omega) (by omega) b
  push_cast at v w
  have d := mul_nonneg (show 0 ≤ (r:ℝ)+1 by positivity)
    (sq_nonneg ((smooth C f r u - twice C f r (2*r+1) u) +
      (smooth C f (2*r+1) u - twice C f r (2*r+1) u)))
  unfold E at v w
  linarith only [v,w,d]

end Moving
end Gap

end PD3
