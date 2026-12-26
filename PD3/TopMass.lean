module

public import PD3.LevelSample

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


theorem base_sum (f : I × X → ℝ) :
    ∑ z ∈ D.base, f z = ∑ x, f (D.i₀,x) := by
  rw [base,face,sum_image (by
    intro x _ y _ e
    exact (Prod.mk.inj e).2)]

def rate (N : ℕ) : ℝ := 1 / (N:ℝ)^2

theorem rate_nonneg (N : ℕ) : 0 ≤ rate N := by unfold rate; positivity

variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  {t : ℕ} {x y : I × X}

include a in
theorem near_site (z : X) : G.dist z (s z) ≤ r+16 := by
  obtain ⟨_,_,d,_,n⟩ := a.chosen z
  exact C.triangle d n

include a in
theorem selected_mass (g : X → ℝ) (n : ∀ x, 0 ≤ g x) :
    ∑ x, g (s x) ≤ size (r+16) * ∑ x, g x := by
  refine le_trans (b := ∑ x, toll G (r+16) g x) ?_ (toll_bound C _ _ n)
  apply sum_le_sum
  intro x _
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun y =>
    ind (G.dist y x ≤ r+16) * g y) (fun y _ => mul_nonneg (ind_mem _).1 (n _)) (mem_univ (s x)))
  rw [ind_true ((C.symm ..).trans_le (a.near_site x)),one_mul]

def heightCost (r : ℕ) := 64*size (r+16)

include a v in
theorem top_mass (m : Moving.Top N t) (y : I × X) (c : ℝ) (u : 0 ≤ c) (z : X) :
    N * Moving.level C (D.potentialAt (fun x => min c (D.damp (rate N) y x)) ∘ s) t z ≤
      heightCost r := by
  let g := D.damp (rate N) y
  let f := D.potentialAt (fun x => min c (g x))
  have n (x) : 0 ≤ g x := Damped.nonneg (D.bare_grounded v.active) (rate_nonneg N) _ _ _
  have h := column_sum (D.bare_grounded v.active) (rate_nonneg N) D.base y
  have p : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt m.1
  change rate N * (∑ z ∈ D.base, g z) ≤ 1 at h
  rw [rate,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity),one_mul,D.base_sum] at h
  have b : ∑ x, f x ≤ (N:ℝ)^2 := (sum_le_sum fun _ _ => min_le_right _ _).trans h
  have e (x) : 0 ≤ f x := le_min u (n _)
  have d := (a.selected_mass f e).trans (mul_le_mul_of_nonneg_left b
    (by unfold size; positivity))
  have j := (Moving.level_mass C (f ∘ s) m (fun x => e _) z).trans
    (mul_le_mul_of_nonneg_left d (by norm_num))
  rw [C.vol_eq] at j
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^2 by positivity)
  change (N:ℝ)^2 * (N * Moving.level C (f ∘ s) t z) ≤ _ * (64 * size (r+16))
  linarith only [j]

end Layout
end Probe
end Gap

end PD3
