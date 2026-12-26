module

public import PD3.ContactCost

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


def regionP (G : Ground X) (r : ℕ) :=
  D.P.biUnion fun z => ball G z.2 (2*r)

include D in
theorem pin_count (C : Chart 3 N G) (r : ℕ) :
    (D.regionP G r).card ≤ D.P.card * (2*(2*r)+1)^3 :=
  card_biUnion_le_card_mul _ _ _ fun _ _ => C.ball_card _ _

theorem confined (C : Chart 3 N G) (u : I × X → ℝ) (p : ∀ t ∈ D.cut, u t = 0)
    {z : I × X} (t : z ∉ D.unmarked)
    (b : ∀ n, G.dist z.2 (D.truePerm^[n] z).2 ≤ 2*r) :
    z.2 ∈ D.regionP G r ∧ (u z)^2 ≤ (D.nearby u G (4*r) z.2)^2 := by
  obtain ⟨n,k⟩ := (not_not.mp (mt mem_dead.mpr t) : Live D.truePerm D.P z)
  have m : D.truePerm^[n+1] z ∈ D.P := by rwa [iterate_succ_apply]
  refine ⟨mem_biUnion.mpr ⟨_,m,mem_ball.mpr ((C.symm ..).trans_le (b _))⟩,?_⟩
  have h := D.local_path u (G := G) (x := z.2) (z := z) (r := 4*r) (n := n+1)
    fun i _ => (b i).trans (by omega)
  rw [p _ (mem_union_left _ m),zero_sub,abs_neg] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}
include a v

theorem reduce (p : ∀ t ∈ D.cut, u t = 0) (t : z ∉ D.unmarked) :
    (u z - D.potentialAt u (s z.2))^2 ≤ D.expense G B j R r l u z.2 ∨
    z.2 ∈ D.regionP G r ∧ (u z)^2 ≤ D.expense G B j R r l u z.2 := by
  by_cases e : ∃ n, 2*r < G.dist z.2 (D.truePerm^[n] z).2
  · exact Or.inl (a.leaving v u t e)
  push Not at e
  obtain ⟨b,f⟩ := D.confined C u p t e
  refine Or.inr ⟨b,f.trans ?_⟩
  unfold expense
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (Grid.charge_nonneg ..))
  exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)

omit a in
theorem expenses (C : Chart 3 N G) (B j R r : ℕ) (k : D.Idle h u) (x : X) :
    D.expense G B j R r l u x ≤ siteCost B j R r K low * D.bareWork u :=
  (single_le_sum (f := D.expense G B j R r l u)
    (fun _ _ => D.expense_nonneg ..) (mem_univ x)).trans (expense_bound u v C B j R r k)

end Layout
end Probe
end Gap

end PD3
