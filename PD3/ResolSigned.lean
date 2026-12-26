module

public import PD3.SelectedCost

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3



open Toth34 Toth34.Readers Toth34.Route
namespace Current
namespace Resol
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {P A : Finset S} {x y z : S} {r t a b : ℝ}

variable (c : Wiring S G) (p : G → Law Bool) (P : Finset S)
    (good : (G → Bool) → Prop) (g : S → S → ℝ)

def excluded (w : G → Bool) :=
  ∑ Y ∈ internal (c.perm w) P,
    (1 - selected c p P good (dead (c.perm w) P \ Y) w) * totalFlow c g Y w

def predictor (w : G → Bool) :=
  excluded c p P good g w + refFlow c p P (selected c p P good) g w

def chargeCost (w : G → Bool) :=
  selected c p P good (dead (c.perm w) P) w * refEnergy c p P g w

theorem excluded_eq (w : G → Bool) :
    excluded c p P good g w =
      deadFlow c P g w - oneFlow c P (selected c p P good) g w := by
  simp only [excluded,sub_mul,one_mul,sum_sub_distrib,totalFlow,internal_sum,deadFlow,oneFlow]

variable {c g} (h : Conserved c g)
include h

theorem predictor_mean :
    (joint p).E (predictor c p P good g) = (joint p).E (deadFlow c P g) := by
  have y := exposure_linear h (selected_within c p P good) (p := p) (P := P)
    (fun _ _ _ k => Accept.grounded (good := good) (of_not_not fun m => k (ind_false m)))
  unfold predictor
  simp only [excluded_eq,Law.add,Law.sub,y,sub_add_cancel]

theorem predictor_cross :
    (joint p).E (fun w => deadFlow c P g w * (deadFlow c P g w - predictor c p P good g w)) =
    (joint p).E (oneCost c P (selected c p P good) (fun _ _ => g)) := by
  let J := selected c p P good
  have y := cross_identity h (selected_within c p P good) (p := p) (P := P)
    (fun _ _ _ k => Accept.grounded (good := good) (of_not_not fun m => k (ind_false m)))
  have a (w) : deadFlow c P g w * (deadFlow c P g w - predictor c p P good g w) =
      deadFlow c P g w * oneFlow c P J g w -
      J (dead (c.perm w) P) w * deadFlow c P g w * residualTrace c p P g (dead (c.perm w) P) w := by
    rw [predictor,excluded_eq,refFlow]
    unfold J
    ring
  rw [show (fun w => deadFlow c P g w * (deadFlow c P g w - predictor c p P good g w)) =
    _ from funext a, Law.sub]
  unfold J
  rw [y,← Law.sub]
  refine (joint p).congr fun w => ?_
  unfold oneFlow oneCost
  dsimp only
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by unfold totalFlow row; ring

theorem predictor_center (t : ℝ) :
    (joint p).E (fun w => deadFlow c P g w ^ 2) ≤
      (joint p).E (chargeCost c p P good g) +
      (joint p).E (fun w => (predictor c p P good g w - t)^2) +
      2 * t * (joint p).E (deadFlow c P g) := by
  let J := selected c p P good
  let F := fun (_ : Finset S) (_ : G → Bool) => g
  have e := exposure_identity (p := p) (P := P) (g := F) (selected_within c p P good)
    (fun _ _ _ => rfl) (fun _ _ _ k => ⟨Accept.grounded (good := good)
      (of_not_not fun m => k (ind_false m)),h.masked _ _⟩)
  have z : 0 ≤ (joint p).E (liveCost c P J F) :=
    (joint p).nonneg_E fun _ => mul_nonneg (ind_mem _).1 (sum_nonneg fun _ _ => sq_nonneg _)
  have y : 2 * (joint p).E (fun w =>
      deadFlow c P g w * (deadFlow c P g w - predictor c p P good g w)) ≤
      (joint p).E (chargeCost c p P good g) := by
    rw [predictor_cross p P good h]
    exact le_trans (le_add_of_nonneg_left z) e.le
  have f (x u : ℝ) : x^2 ≤ 2 * (x * (x-u)) + (u-t)^2 + 2*t*x := by
    linarith only [sq_nonneg (x-(u-t))]
  apply ((joint p).mono (fun w => f (deadFlow c P g w) (predictor c p P good g w))).trans
  rw [Law.add,Law.add,Law.const_mul,Law.const_mul]
  exact add_le_add (add_le_add y le_rfl) le_rfl


theorem signed_estimate (V : (G → Bool) → ℝ) (t : ℝ) :
    let μ := joint p
    let y := predictor c p P good g
    let b := μ.E (deadFlow c P g)
    μ.E (fun w => deadFlow c P g w ^ 2) ≤
      μ.E (chargeCost c p P good g) + b^2 +
      μ.E (fun w => (V w - t)^2) +
      2 * μ.E (fun w => (y w - b) * (y w - V w)) := by
  intro μ y b
  have z : μ.E y = b := predictor_mean p P good h
  have m := predictor_center p P good h 0
  simp only [sub_zero,mul_zero,zero_mul,add_zero] at m
  change μ.E (fun w => deadFlow c P g w ^ 2) ≤
    μ.E (chargeCost c p P good g) + μ.E (fun w => y w ^ 2) at m
  have r (x u : ℝ) : x^2 ≤ b^2 + (u-t)^2 + 2*((x-b)*(x-u)) + 2*t*(x-b) := by
    linarith only [sq_nonneg ((x-b)-(u-t))]
  have l := μ.mono (fun w => r (y w) (V w))
  rw [Law.add,Law.add,Law.add,Law.const,Law.const_mul,Law.const_mul,Law.sub,z,Law.const] at l
  linarith only [m,l]


omit h in
theorem excluded_abs (w : G → Bool) :
    |excluded c p P good g w| ≤ lost c p P good g w := by
  unfold excluded lost
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun Y _ => ?_)
  unfold selected
  by_cases j : Accept c p P good (dead (c.perm w) P \ Y) w <;> simp [j]

def clamp (Q t : ℝ) := min Q (max (-Q) t)

omit h in
theorem clamp_bound {Q : ℝ} (q : 0 ≤ Q) (t : ℝ) : |clamp Q t| ≤ Q := by
  rw [clamp,abs_le]
  exact ⟨le_min (by linarith) (le_max_left ..),min_le_left ..⟩

omit h in
theorem clamp_near {Q B : ℝ} (e : |B| ≤ Q) (t : ℝ) : |B-clamp Q t| ≤ |B-t| := by
  obtain ⟨s,w⟩ := abs_le.mp e
  have u := abs_le.mp (le_refl |B-t|)
  unfold clamp
  rw [abs_le]
  cases le_total t (-Q) with
  | inl i => rw [max_eq_left i,min_eq_right (by linarith)]; constructor <;> linarith
  | inr i =>
    rw [max_eq_right i]
    cases le_total Q t with
    | inl j => rw [min_eq_left j]; constructor <;> linarith
    | inr j => rw [min_eq_right j]; exact u

omit h in
theorem clamp_cost {Q B : ℝ} (e : |B| ≤ Q) (F H S t : ℝ) :
    (F-clamp Q t)^2 ≤
      8*(F-B)^2 + 6*(F-H)^2 + 8*Q*|H-S| + 6*(S-t)^2 := by
  let x := |B-clamp Q t|
  have n := (abs_nonneg B).trans e
  have l : x ≤ Q + Q := (abs_sub ..).trans (add_le_add e (clamp_bound n _))
  have m : x ≤ |B-F| + |F-H| + |H-S| + |S-t| := by
    apply (clamp_near e t).trans
    apply (abs_sub_le _ S _).trans
    exact add_le_add ((abs_sub_le _ H _).trans (add_le_add (abs_sub_le _ F _) le_rfl)) le_rfl
  have w := mul_le_mul_of_nonneg_left m (show 0 ≤ x from abs_nonneg _)
  have d := mul_le_mul_of_nonneg_right l (abs_nonneg (H-S))
  have p (a : ℝ) : x * |a| ≤ x^2/6 + 3*a^2/2 := by
    linarith only [sq_nonneg (x-3*|a|),sq_abs a]
  have z : x^2 ≤ 3*(B-F)^2 + 3*(F-H)^2 + 4*Q*|H-S| + 3*(S-t)^2 := by
    linarith only [w,d,p (B-F),p (F-H),p (S-t)]
  unfold x at z
  rw [sq_abs] at z
  linarith only [z,sq_nonneg (F-2*B+clamp Q t)]

end Resol
end Current

end PD3
