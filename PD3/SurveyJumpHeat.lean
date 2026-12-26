module

public import PD3.SurveyJump

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Survey
open Current Current.Damped Probe
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Survey I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}

open Probe.Layout
variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}
variable {t d : ℕ} {W : Finset X}
variable {Y : Finset (I × X)} {f : I → ℝ}
variable {ι : Type} [Fintype ι] {Z : ι → X → ℝ}

include v

theorem hit_active {i : I} (w : i ∈ freeHits D) : h i = true :=
  Flags.status (p := low) (by rw [← v.rates]; exact v.active) (mem_filter.mp w).2.2

theorem hit_bound : ((freeHits D).card:ℝ) ≤ K * vol X :=
  (Nat.cast_le.mpr (card_le_card (show freeHits D ⊆ univ.filter fun i => h i = true from
    fun _ j => mem_filter.mpr ⟨mem_univ _,hit_active v j⟩))).trans v.toWindow.candidates

theorem jump_heat {i : I} (w : i ∈ freeHits D) :
    low * jumpAt D u i ^ 2 ≤ 4 * ∑ x, D.heatAt u (i,x) := by
  have c := (mem_filter.mp w).2.1
  have p := v.positive
  have g : ∀ b, low ≤ (D.p i).mass b := by rw [v.rates]; exact Flags.both p v.half (hit_active v w)
  let e := D.C.edge i
  have t (b) (x : X) : low * (u (D.frozen.perm (fun _ => b) (i,x)) - u (i,x))^2 ≤
      ∑ y, D.heatAt u (i,y) :=
    ((mul_le_mul_of_nonneg_right (g b) (sq_nonneg _)).trans
      (D.heat_lower u i x (fun _ => b))).trans
      (single_le_sum (f := fun y => D.heatAt u (i,y)) (fun y _ => D.heat_nonneg u _) (mem_univ x))
  have e₁ : D.frozen.perm (fun _ => true) (i,e.x) = (D.C₀.next i,e.y) := by
    change D.C₀.perm (blend D.hiddenBits D.w (fun _ => true)) (i,(D.C₀.edge i).x) =
      (D.C₀.next i,(D.C₀.edge i).y)
    simp [Circuit.action,blend,c]
  have e₂ : D.frozen.perm (fun _ => false) (i,e.y) = (D.C₀.next i,e.y) := by
    change D.C₀.perm (blend D.hiddenBits D.w (fun _ => false)) (i,e.y) = _
    simp [Circuit.action,blend,c]
  have x := t true e.x
  have y := t false e.y
  rw [e₁] at x
  rw [e₂] at y
  change low*(u (i,e.x) - u (i,e.y))^2 ≤ _
  linarith only [x,y,mul_nonneg p.le
    (sq_nonneg (2*u (D.C₀.next i,e.y) - u (i,e.x) - u (i,e.y)))]

theorem jump_sum :
    ∑ i ∈ freeHits D, jumpAt D u i ^ 2 ≤ (4/low)*D.bareWork u := by
  have p := v.positive
  rw [div_mul_eq_mul_div,le_div_iff₀' p,← D.bill_sum,mul_sum]
  unfold bill
  conv_rhs => rw [sum_comm,mul_sum]
  refine (sum_le_sum fun i w => jump_heat v u w).trans ?_
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  exact fun i _ _ => mul_nonneg (by norm_num) (sum_nonneg fun x _ => D.heat_nonneg u _)

end Layout

end Survey
end Gap

end PD3
