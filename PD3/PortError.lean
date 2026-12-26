module

public import PD3.PortSplit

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


variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}

variable {t : ℕ}

def portLoss (B j R r : ℕ) (K low : ℝ) :=
  K * (2 * siteCost B j R r K low + 54 * spatialLoss B j R r K low)

theorem port_nonneg (B j R r : ℕ) (p : 0 ≤ K) (b : 0 < low) :
    0 ≤ portLoss B j R r K low := by
  obtain ⟨l,h,_⟩ := losses B j R r 0 p b
  unfold portLoss
  positivity

omit [Fintype X] in
theorem step_square (φ : X → ℝ) {y : X} {e : Bond X}
    (g : e ∈ G.edges) (b : e.Touch y) :
    (φ y - φ e.x)^2 ≤ Grid.charge G ∅ φ y 1 := by
  rcases b with rfl|rfl
  · simpa using Grid.charge_nonneg G ∅ φ e.x 1
  have d := (G.step e.y _ g).1
  rw [G.self,zero_add] at d
  have k := single_le_sum (s := G.edges) (f := fun b =>
    ind (G.dist e.y b.x ≤ 1) * b.cost ∅ φ)
    (fun b _ => mul_nonneg (ind_mem _).1 (b.cost_nonneg _ _)) g
  rw [sub_sq_comm]
  simpa [Grid.charge,ind_true d,Bond.cost] using k

include a v

theorem outer_slot (p : ∀ z ∈ D.cut, u z = 0) (w : z ∈ D.outerPorts G r h) :
    (D.offset s u z)^2 ≤ 2 * D.expense G B j R r l u z.2 +
      2 * Grid.charge G ∅ (D.potentialAt u ∘ s) z.2 1 := by
  obtain ⟨q,n⟩ := mem_sdiff.mp w
  have g := (mem_sdiff.mp q)
  have t := (a.reduce v u p g.2).resolve_right
    (fun e => n (mem_filter.mpr ⟨q,e.1⟩))
  have e := step_square (D.potentialAt u ∘ s) (v.edges z.1) ((D.in_slit ..).mp g.1).2.1
  simp only [comp_apply] at e
  unfold offset
  linarith only [t,e,sq_nonneg (u z - 2*D.potentialAt u (s z.2) +
    D.potentialAt u (s (D.C.edge z.1).x))]

theorem outer_sum (k : D.Idle h u) (p : ∀ z ∈ D.cut, u z = 0) :
    ∑ z ∈ D.outerPorts G r h, (D.offset s u z)^2 ≤
      portLoss B j R r K low * D.bareWork u := by
  let F := fun x => 2 * D.expense G B j R r l u x +
    2 * Grid.charge G ∅ (D.potentialAt u ∘ s) x 1
  have b (x) : 0 ≤ F x := add_nonneg (mul_nonneg (by norm_num) (D.expense_nonneg ..))
    (mul_nonneg (by norm_num) (Grid.charge_nonneg ..))
  refine (sum_le_sum (fun _ w => a.outer_slot v u p w)).trans ?_
  refine ((sum_le_sum_of_subset_of_nonneg D.outer_subset
    (fun z _ _ => b z.2)).trans (v.slit_total F b)).trans ?_
  rw [portLoss,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ v.bound
  have t₀ := Tent.local_total C (D.potentialAt u ∘ s) 1
  norm_num at t₀
  unfold F
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [t₀,a.grid u v k,expense_bound u v C B j R r k]

theorem inner_sum (m : Moving.Top N t) (b : fixedPin D C B J R q l)
    (k : D.Idle h u) (p : ∀ z ∈ D.cut, u z = 0) :
    ∑ z ∈ D.innerPorts G r h, (D.offset s u z)^2 ≤
      (D.innerPorts G r h).card * (4 * pointLoss B j R r t K low) * D.bareWork u := by
  rw [mul_assoc]
  refine (sum_le_card_nsmul _ _ _ ?_).trans_eq (nsmul_eq_mul ..)
  intro z _
  have d := a.uniform v u b m k p z
  have e := a.uniform v u b m k p (D.i₀,s (D.C.edge z.1).x)
  unfold offset potentialAt
  linarith only [d,e,sq_nonneg (u z + u (D.i₀,s (D.C.edge z.1).x))]

end Layout
end Probe
end Gap

end PD3
