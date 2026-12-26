module

public import PD3.CoarseVector
public import PD3.ArcMass

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

variable {X : Type} [Fintype X] [DecidableEq X] {τ : Perm X}
  {P Q : Finset X} {z : X} {J : Finset I} {w : I → X}

omit [Fintype X] in
theorem internal_drop (e : P ⊆ Q) (l : Live τ P z) (d : tip τ Q z ∉ P) :
    lag τ P (tip τ Q z) < lag τ P z := by
  have b : lag τ Q z < lag τ P z :=
    lt_of_le_of_ne (lag_le (e l.mem)) fun u => d (by rw [Current.tip,u]; exact l.mem)
  have v : τ^[lag τ P z - (lag τ Q z + 1)] (τ (tip τ Q z)) ∈ P := by
    rw [Current.tip,← iterate_succ_apply' τ,← iterate_add_apply,Nat.sub_add_cancel b]
    exact l.mem
  exact (lag_le v).trans_lt (by omega)

omit [DecidableEq I] in
theorem next_jump (d : Injective w) (τ : Perm X) (J : Finset I) (i : I) :
    Route.exit τ (J.image w) (w i) = arrival τ (J.image w) (w (order τ w i)) := by
  rw [first_arrival (pin_live τ (pinned w i)) (show J.image w ⊆ pins w from image_mono w (subset_univ J)),order_next τ d i]

theorem labels_exit (d : Injective w) (τ : Perm X) (J : Finset I) (i : I) :
    Route.exit τ (J.image w) (w i) = Option.map w (Route.exit (order τ w) J i) := by
  by_cases u : Live (order τ w) J i ∨ Live τ (J.image w) (w i)
  · rw [next_jump d,← arrival_next,arrival,arrival]
    by_cases a : order τ w i ∈ J
    · rw [ite_eq_left a,ite_eq_left (mem_image_of_mem w a)]
      rfl
    have b : w (order τ w i) ∉ J.image w := by
      intro l
      obtain ⟨j,hj,e⟩ := mem_image.mp l
      exact a (d e ▸ hj)
    rw [ite_eq_right a,ite_eq_right b,labels_exit d τ J (order τ w i)]
  rw [exit_none.mpr (not_or.mp u).1,exit_none.mpr (not_or.mp u).2]
  rfl
termination_by if Live (order τ w) J i then lag (order τ w) J i else lag τ (J.image w) (w i)
decreasing_by
  rw [live_forward a]
  split
  · rw [lag_succ ‹Live (order τ w) J i› a]
    omega
  have h := u.resolve_left ‹¬ Live (order τ w) J i›
  rw [← order_next τ d i] at b ⊢
  exact internal_drop (show J.image w ⊆ pins w from image_mono w (subset_univ J)) h b

omit [Fintype X] in
theorem exit_tail {z : X} (h : P ⊆ Q) (e : Live τ Q z) (f : X → ℝ) (u : X) :
    tailFlow τ Q (fun y => ind (Route.exit τ P y = some u)*f y) z =
    ind (Route.exit τ P z = some u) * tailFlow τ Q f z := by
  by_cases a : τ z ∈ Q
  · rw [tail_pin a,tail_pin a]
  rw [tail_next e a,tail_next e a,exit_forward (mt (@h _) a),
    exit_tail h ((live_forward a).mpr e),mul_add]
termination_by lag τ Q z
decreasing_by rw [lag_succ e a]; omega

theorem exit_sum (τ : Perm X) (h : P ⊆ Q) (f : X → ℝ) (u : X) :
    ∑ y ∈ Q, ind (Route.exit τ P y = some u)*tailFlow τ Q f y =
    ∑ y, ind (Route.exit τ P y = some u)*f y := by
  rw [sum_congr rfl (fun _ e => (exit_tail h (pin_live τ e) f u).symm),tail_partition]
  apply sum_subset (subset_univ _)
  intro y _ k
  have d : ¬ Live τ P y := fun a => k (mem_compl.mpr (mt mem_dead.mp
    (not_not.mpr (show Live τ Q y from ⟨_,h a.mem⟩))))
  simp [exit_none.mpr d,ind]

def received (τ : Perm X) (w : I → X) (f : X → ℝ) (i : I) :=
  tailFlow τ (pins w) f (w ((order τ w).symm i))

theorem full_collect (d : Injective w) (τ : Perm X) (J : Finset I) (f : X → ℝ) (a : I) :
    collect univ J (received τ w f) (order τ w) a =
      ∑ y, ind (Route.exit τ (J.image w) y = some (w a)) * f y := by
  rw [← exit_sum τ (show J.image w ⊆ pins w from image_mono w (subset_univ J)),
    pins,sum_image d.injOn,collect,← Equiv.sum_comp (order τ w)]
  refine sum_congr rfl fun i _ => ?_
  rw [arrival_next,labels_exit d,received,Equiv.symm_apply_apply]
  cases e : Route.exit (order τ w) J i with
  | none => simp [ind]
  | some j => simp only [Option.map_some,Option.some.injEq,d.eq_iff]; rfl

def delivered (τ : Perm X) (P : Finset X) (f : X → ℝ) (u : X) :=
  ∑ y, ind (Route.exit τ P y = some u)*f y

theorem to_tip (τ : Perm X) (a : z ∈ P) (f : X → ℝ) :
    delivered τ P f (tip τ P z) = tailFlow τ P f z := by
  rw [delivered,← exit_sum τ (Subset.refl P),sum_eq_single_of_mem z a]
  · rw [exit_tip (pin_live τ a),ind_true rfl,one_mul]
  intro x u v
  rw [exit_tip (pin_live τ u),ind_false (fun e => v (tip_inj u a (Option.some.inj e))),zero_mul]

theorem sum_delivered (τ : Perm X) (P : Finset X) (f : X → ℝ) (H : ℝ → ℝ) :
    ∑ x ∈ P, H (delivered τ P f x) = ∑ x ∈ P, H (tailFlow τ P f x) := by
  have e := tip_perm τ P
  have h : P.image (tip τ P) = P := eq_of_subset_of_card_le (image_subset_iff.mpr e.1)
    (card_image_of_injOn e.2.1).ge
  exact (sum_congr h.symm (fun _ _ => rfl)).trans
    ((sum_image e.2.1).trans (sum_congr rfl (fun _ k => congrArg H (to_tip τ k f))))

theorem full_sum (d : Injective w) (τ : Perm X) (J : Finset I) (f : X → ℝ) (H : ℝ → ℝ) :
    ∑ i ∈ J, H (collect univ J (received τ w f) (order τ w) i) =
    ∑ y ∈ J.image w, H (tailFlow τ (J.image w) f y) := by
  rw [← sum_delivered,sum_image d.injOn]
  exact sum_congr rfl fun i _ => congrArg H (full_collect d τ J f i)

theorem full_net (d : Injective w) (τ : Perm X) (J : Finset I)
    (f : X → ℝ) (a : ∑ x, f x = 0) :
    T J (collect univ J (received τ w f) (order τ w)) = -(∑ y ∈ dead τ (J.image w), f y) := by
  change (∑ i ∈ J, id (collect univ J (received τ w f) (order τ w) i)) = _
  rw [full_sum d]
  simp only [id_eq,tail_partition]
  exact eq_neg_of_add_eq_zero_left ((sum_compl_add_sum ..).trans a)

end Coarse
end Marks

end PD3
