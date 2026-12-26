module

public import PD3.WeightOscillation

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (good : (G → Bool) → Prop)

/-- Charge each omitted cycle only once, by the rows that it visits. -/
theorem lost_le (g : S → S → ℝ) (w : G → Bool) (L : S → ℝ)
    (b : ∀ z, 0 ≤ L z)
    (e : ∀ Y ∈ internal (c.perm w) P, ¬Accept c p P good (dead (c.perm w) P \ Y) w →
      |totalFlow c g Y w| ≤ ∑ z ∈ Y, L z) :
    lost c p P good g w ≤ ∑ z, L z := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (dead (c.perm w) P))
    (fun z _ _ => b z))
  rw [← internal_sum]
  refine sum_le_sum fun Y h => ?_
  by_cases d : Accept c p P good (dead (c.perm w) P \ Y) w
  · rw [ind_false (not_not.mpr d),zero_mul]
    exact sum_nonneg fun z _ => b z
  rw [ind_true d,one_mul]
  exact e _ h d

end Current

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


open Alarm
variable (C : Chart 3 N G) {q : ℝ} {s : X → X}

variable {D C} {Y : Finset (I × X)} {f : I → ℝ} {T : ℕ}
    {good : (I → Bool) → Prop}
namespace Window
variable (v : D.Window G l h K low) (a : D.Layout C B J j R r q l s)
  (b : D.Sectioned G N f) (stable : ∀ i, h i = true → good (update D.w i true))
  (t : Y ∈ internal D.truePerm D.P)
  (n : ¬Accept D.C₀.wiring D.p D.P good (D.unmarked \ Y) D.w)

include v a b stable t n in
theorem lost_on_cycle (p : 0 < T) (x : X) :
    |totalFlow D.C₀.wiring (D.test f (Tent.weight G T x)) Y D.w| ≤
      ∑ z ∈ Y, ind (z ∈ D.slit h (ball G x (T+2*r+1))) * ((2*r+1:ℕ):ℝ) / (T:ℝ)^3 := by
  obtain ⟨y,k⟩ := (internal_iff.mp t).2.2.1
  let U := fun z : I × X => row D.C₀.wiring (GateCharge.spatial D.C₀ f) D.w z
  let V := Tent.weight G T x
  have e : totalFlow D.C₀.wiring (D.test f V) Y D.w =
      ∑ z ∈ Y, U z * (V (D.C.edge z.1).x - V y.2) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    have eq : ∑ z ∈ Y, U z = 0 := v.zero_cycle a b stable t n
    rw [eq,zero_mul,sub_zero]
    exact sum_congr rfl fun z _ => D.test_row f V z _
  rw [e]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z l =>
    v.row_oscillation C b.1 p x y.2 (v.omitted_local a stable t n k l))

include v a b stable in
theorem lost_ball (p : 0 < T) (x : X) :
    lost D.C₀.wiring D.p D.P good (D.test f (Tent.weight G T x)) D.w ≤
      ((D.slit h (ball G x (T+2*r+1))).card : ℝ) * ((2*r+1:ℕ):ℝ) / (T:ℝ)^3 := by
  let Z := D.slit h (ball G x (T+2*r+1))
  have e : (∑ z : I × X, ind (z ∈ Z)) = Z.card := by rw [Flags.sum_mark]; simp
  refine le_trans (lost_le _ _ _ _ _ _ (fun z =>
    ind (z ∈ Z) * ((2*r+1:ℕ):ℝ) / (T:ℝ)^3) (fun z => ?_)
      (fun _ k m => v.lost_on_cycle a b stable k m p x)) ?_
  · have := (ind_mem (z ∈ Z)).1
    positivity
  simp only [div_eq_mul_inv,← sum_mul,e]
  exact le_rfl


/- An upper bound uniform in the test radius as soon as T ≥ r.
The factor T³ in the Lipschitz estimate cancels the count of sites. -/
include v a b stable in
theorem small_loss (p : 0 < T) (j : r ≤ T) (x : X) :
    lost D.C₀.wiring D.p D.P good (D.test f (Tent.weight G T x)) D.w ≤
      729 * K * (2*(r:ℝ)+1) := by
  have h₀ : ((ball G x (T+2*r+1)).card : ℝ) ≤ (9 * (T:ℝ))^3 := by
    exact_mod_cast (C.ball_card x _).trans (Nat.pow_le_pow_left (by omega : 2*(T+2*r+1)+1 ≤ 9*T) 3)
  have k := (v.slit_card _).trans (mul_le_mul_of_nonneg_right h₀ v.bound)
  refine (v.lost_ball a b stable p x).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  refine (mul_le_mul_of_nonneg_right k (Nat.cast_nonneg _)).trans_eq ?_
  push_cast
  ring


end Window
end Probe
end Gap

end PD3
