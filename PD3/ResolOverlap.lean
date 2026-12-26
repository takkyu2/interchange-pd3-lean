module

public import PD3.ResolSum
public import PD3.SlitSums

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


open Current.Resol

def events (h : I → Bool) := D.base ∪ D.slit h univ

theorem base_subset : D.base ⊆ D.events h := subset_union_left

namespace Window
variable {D} (v : D.Window G l h K low)
include v

theorem event_sum (g : X → ℝ) (n : ∀ x, 0 ≤ g x) :
    ∑ z ∈ D.events h, g z.2 ≤ (1+K) * ∑ x, g x := by
  have e : (∑ z ∈ D.base ∪ D.slit h univ, g z.2) + (∑ z ∈ D.base ∩ D.slit h univ, g z.2) =
      (∑ z ∈ D.base, g z.2) + ∑ z ∈ D.slit h univ, g z.2 := sum_union_inter
  rw [D.base_sum] at e
  rw [add_mul,one_mul]
  unfold events
  apply le_trans _ (add_le_add le_rfl (v.slit_total g n))
  exact (le_add_of_nonneg_right (sum_nonneg fun z _ => n z.2)).trans_eq e

theorem event_volume : ((D.events h).card : ℝ) ≤ (1+K) * vol X := by
  simpa [vol] using v.event_sum (fun _ => 1) (fun _ => zero_le_one)

end Window

def profile (G : Ground X) (M : ℝ) (y x : X) := M / ((G.dist x y:ℝ)+1)

variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  {t k : ℕ} {β M : ℝ} {x y : I × X}

variable {F : I × X → ℝ}
variable (c : Chart 3 N G) (n : 0 ≤ M)
    (b : ∀ z, 0 ≤ F z)
    (d : ∀ z, ((G.dist z.2 y.2:ℝ)+1)*F z ≤ M)

include n in
omit [DecidableEq X] [Fintype X] in
theorem profile_spec (y : X) (x : X) :
    0 ≤ profile G M y x ∧ ((G.dist x y:ℝ)+1)*profile G M y x ≤ M := by
  unfold profile
  exact ⟨by positivity,le_of_eq (mul_div_cancel₀ _ (by positivity))⟩

include b d in
omit [DecidableEq I] [DecidableEq X] [Fintype I] [Fintype X] in
theorem profile_square (z : I × X) : F z ^ 2 ≤ profile G M y.2 z.2 ^ 2 :=
  pow_le_pow_left₀ (b z) ((le_div_iff₀' (by positivity : 0 < (G.dist z.2 y.2:ℝ)+1)).mpr (d z)) _

include v c n b d
theorem all_square (u : Moving.Top N t) :
    ∑ z ∈ D.events h, F z ^ 2 ≤ (1+K)*(1000*N*M^2) := by
  apply le_trans (sum_le_sum fun z _ => profile_square b d z)
  apply (v.event_sum (fun x => profile G M y.2 x ^ 2) (fun _ => sq_nonneg _)).trans
  exact mul_le_mul_of_nonneg_left (Moving.square_sum c
    (fun x => (profile_spec n _ x).1) (fun x => (profile_spec n _ x).2) u)
    (add_nonneg zero_le_one v.bound)

theorem short_square (m : 0 ≤ β) (p : β*((2:ℝ)^k)^2 ≤ 1)
    (w : β * ∑ z ∈ D.events h, F z ≤ 1) :
    (2:ℝ)^k * (β * ∑ z ∈ D.events h, F z ^ 2) ≤
      (1+K)*(125*M^2)+M := by
  let U := ball G y.2 (2^k)
  let g := fun x => if x ∈ U then profile G M y.2 x ^ 2 else 0
  have j : ∑ x, g x ≤ 125*2^k*M^2 := by
    unfold g
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    exact Moving.shell_square c (fun x => (profile_spec n _ x).1)
      (fun x => (profile_spec n _ x).2) _
  have u := (v.event_sum g (fun x => by unfold g; split <;> positivity)).trans
    (mul_le_mul_of_nonneg_left j (add_nonneg zero_le_one v.bound))
  have s : 0 ≤ 1 + K := add_nonneg zero_le_one v.bound
  have q (z : I × X) : (2:ℝ)^k * F z ^ 2 ≤ 2^k * g z.2 + M * F z := by
    by_cases l : z.2 ∈ U
    · rw [show g z.2 = _ from ite_eq_left l]
      exact (mul_le_mul_of_nonneg_left (profile_square b d z) (by positivity)).trans
        (le_add_of_nonneg_right (mul_nonneg n (b z)))
    rw [show g z.2 = _ from ite_eq_right l,mul_zero,zero_add,pow_two,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (b z)
    have i : (2:ℝ)^k ≤ (G.dist z.2 y.2:ℝ)+1 := by
      unfold U at l
      rw [mem_ball,c.symm] at l
      exact_mod_cast (show (2:ℕ)^k ≤ G.dist z.2 y.2+1 by omega)
    exact (mul_le_mul_of_nonneg_right i (b z)).trans (d z)
  have l := mul_le_mul_of_nonneg_left (sum_le_sum (s := D.events h) fun z _ => q z) m
  simp only [sum_add_distrib,← mul_sum] at l
  linarith only [l, mul_le_mul_of_nonneg_left u (show 0 ≤ β * 2^k by positivity),
    mul_le_mul_of_nonneg_right p (show 0 ≤ (1+K)*(125*M^2) by positivity),
    mul_le_mul_of_nonneg_left w n]

end Layout
end Probe
end Gap

end PD3
