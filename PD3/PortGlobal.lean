module

public import PD3.PortLevels

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Current
variable (D : Probe I X) {ψ : X → X} {Z : Finset X} {l m : List I}
  {h : I → Bool} {K q : ℝ} {u : I × X → ℝ} {z : I × X}

open Probe.Layout
variable {Y : Finset (I × X)} {f : I → ℝ} {η : X → ℕ}

variable {t τ : ℕ}

theorem full_variation (u : I × X → ℝ) (stop : ∀ t ∈ D.cut, u t = 0) (z : I × X) :
    |u z| ≤ ∑ x, D.flux u x := by
  by_cases b : z ∈ D.unmarked
  · rw [stop z (mem_union_right D.P b),abs_zero]
    exact sum_nonneg fun x _ => D.flux_nonneg u x
  obtain ⟨m,a⟩ := (not_not.mp (mt mem_dead.mpr b) : Live D.truePerm D.P z)
  have t : ∃ n, D.truePerm^[n] z ∈ D.P := ⟨m+1,by rwa [iterate_succ_apply]⟩
  let k := Nat.find t
  have h : D.truePerm^[k] z ∈ D.P := Nat.find_spec t
  have inj := segment_inj D.truePerm z (· ∈ D.P) k h fun _ l => Nat.find_min t l
  have s := segment_var D.truePerm u z k
  rw [stop _ (mem_union_left _ h),zero_sub,abs_neg,
    ← sum_image (f := fun t => |u (D.truePerm t) - u t|) inj] at s
  refine (s.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _))).trans_eq ?_
  rw [Fintype.sum_prod_type,sum_comm]
  rfl

theorem square_variation (v : Thin D h p) (u : I × X → ℝ) (k : D.Idle h u) :
    (∑ x, D.flux u x)^2 ≤ (sumW D.C h 2/p) * D.bareWork u := by
  have hp := v.positive
  have s := Probe.weighted_cauchy univ (fun x => weight D.C h x / p) (D.bill u) (D.flux u)
    (fun x => div_nonneg (zero_le_one.trans (one_weight ..)) hp.le)
    (fun x => sum_nonneg fun _ _ => D.heat_nonneg u _) (fun x _ => v.flux_nn u k x)
  rw [← sum_div,D.bill_sum] at s
  exact s.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum fun x _ => le_self_pow₀ (one_weight ..) (by decide)) hp.le) (D.bare_nonneg _))

theorem supremum_bound (v : Thin D h p) (a : ∀ i, |f i| ≤ 1)
    (u : I × X → ℝ) (stop : ∀ t ∈ D.cut, u t = 0) :
    refreshed D f u ≤ sumW D.C h 2 * ∑ x, D.flux u x := by
  let M := ∑ x, D.flux u x
  have e : 0 ≤ M := sum_nonneg fun x _ => D.flux_nonneg u x
  have t := counted_slits D (h := h) (fun _ => M) (fun _ => e)
  refine le_trans (b := ∑ z, ind (z ∈ D.slit h univ) * M) ?_ ?_
  · refine sum_le_sum fun z _ => ?_
    rw [Current.drift,← Law.mul_const,← (joint D.p).const (ind _ * M)]
    refine (joint D.p).mono_on fun w s => ?_
    by_cases c : row D.bare (D.bias f) w z = 0
    · rw [c,zero_mul]
      exact mul_nonneg (ind_mem _).1 e
    rw [ind_true (open_slit D v s c),one_mul]
    have q : |row D.bare (D.bias f) w z| ≤ 1 := by
      unfold row Probe.bias mask
      split
      · norm_num
      exact (D.spatial_bound f _ _).trans (a z.1)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) q).trans (full_variation D u stop z)
  rw [← sum_mul,hits_sum,filter_mem_eq_inter,univ_inter]
  simp only [sum_const,nsmul_eq_mul] at t
  refine t.trans ?_
  unfold sumW
  rw [sum_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_self_pow₀ (one_weight ..) (by decide))) e


theorem polynomial_work (v : Thin D h p) (a : ∀ i, |f i| ≤ 1) :
    D.bareWork (D.compensator f) ≤ 4*(sumW D.C h 2)^3/p := by
  have hp := v.positive
  let u := D.compensator f
  have s := D.bare_nonneg u
  have g := supremum_bound D v a u (potential_zero (D.bare_grounded v.active) _)
  have w : D.bareWork u = 2 * refreshed D f u := adjusted_work D v.active f
  have y := square_variation D v u (adjusted_idle D v f)
  rcases s.eq_or_lt with e | he
  · rw [← show 0 = D.bareWork (D.compensator f) from e]
    unfold sumW
    positivity
  apply le_of_mul_le_mul_right _ he
  change D.bareWork u * D.bareWork u ≤ _
  rw [← pow_two]
  refine (pow_le_pow_left₀ s (w.trans_le (mul_le_mul_of_nonneg_left g
    (by norm_num : (0:ℝ) ≤ 2))) 2).trans ?_
  rw [← mul_assoc,mul_pow]
  exact (mul_le_mul_of_nonneg_left y (sq_nonneg _)).trans_eq (by ring)



theorem empty_ref (c : Wiring X I) (p : I → Law Bool) (F : X → X → ℝ) (w : I → Bool) :
    refEnergy c p ∅ F w = 0 := by
  have h (c : Wiring X I) : Grounded c p univ := by
    intro U d _
    exact eq_empty_of_forall_notMem fun x hx => disjoint_left.mp d (mem_univ x) hx
  have z (c : Wiring X I) (g : X → X → ℝ) (x : X) : potential c p univ g x = 0 :=
    potential_zero (h _) _ _ (mem_univ x)
  simp [refEnergy,remaining,no_pins,Current.energy,freshEnergy,row,correct,z,mask,Law.const]

theorem cubic_reference (S : Schedule I X) (hp : 0 < p) (c : p ≤ 1/2)
    (a : ∀ i, |f i| ≤ 1) (o : Scene I X)
    (z : 0 < (joint (Flags.rates p o.2.1)).mass o.2.2) :
    referenceMean S f p o ≤ (2+8/p)*(sumW S o.2.1 2)^3 := by
  by_cases t : o.1.Nonempty
  · obtain ⟨x,hx⟩ := t
    let D := Probe.mk S (Flags.rates p o.2.1) o.1 ∅ x o.2.2
    have y : D.P = face S.circuit.first o.1 := congrArg (face _) (insert_eq_of_mem hx)
    have v : Thin D o.2.1 p := ⟨z,rfl,hp,c⟩
    have b := (reference_cost D v a).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (polynomial_work D v a) (by norm_num : (0:ℝ) ≤ 2)))
    rw [y] at b
    have g : 1 ≤ sumW S o.2.1 2 :=
      (one_le_pow₀ (one_weight S o.2.1 x)).trans
        (single_le_sum (f := fun y => weight S o.2.1 y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _))
    refine b.trans ?_
    change 2*sumW S o.2.1 2 + 2*(4*(sumW S o.2.1 2)^3/p) ≤ _
    refine (add_le_add (mul_le_mul_of_nonneg_left (le_self_pow₀ g (show 3 ≠ 0 by decide))
      (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans_eq (by ring)
  rw [referenceMean,not_nonempty_iff_eq_empty.mp t,face,image_empty,empty_ref]
  unfold sumW
  positivity


end Conduct
end Gap

end PD3
