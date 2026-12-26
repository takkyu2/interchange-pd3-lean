module

public import PD3.Port

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j k r R : ℕ} (C : Chart 3 N G)


variable {O : Finset X} {H : ℕ} {s : X → X}

def size (r : ℕ) : ℝ := ((2*r+1:ℕ):ℝ)^3

include C in
theorem sum_local (O : Finset X) (f : X → ℝ) (r : ℕ) :
    ∑ x, charge G O f x r ≤ size r * G.energy O f := by
  unfold charge Ground.energy
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro e _
  rw [← sum_mul,hits_sum]
  apply mul_le_mul_of_nonneg_right _ (e.cost_nonneg _ _)
  have l : univ.filter (fun x => G.dist x e.x ≤ r) ⊆ ball G e.x r :=
    fun x hx => mem_ball.mpr ((C.symm e.x x).trans_le (mem_filter.mp hx).2)
  unfold size
  exact_mod_cast (card_le_card l).trans (C.ball_card _ _)

def localLoss (B j r R : ℕ) : ℝ := 16*pathFactor B^2*size (radius B j r R)

theorem localLoss_nonneg (B j r R : ℕ) : 0 ≤ localLoss B j r R := by
  unfold localLoss size
  positivity

/-- Comparison to any second selection in the same neighbourhood, in
squared norm summed over the torus. -/
theorem comparison (f : X → ℝ) (g : RangeOK B N J) (a : Ample B)
    (k : j ≤ J) (w : 2*r+16 ≤ B^j) (b : 16 ≤ R)
    (p : ∀ x, port C B J R (2*r) O x (s x)) {t : X → X}
    (q : ∀ x, port C B J R (2*r) O x (t x)) :
    ∑ x, (f (s x) - f (t x))^2 ≤ localLoss B j r R * G.energy O f := by
  refine (sum_le_sum fun x _ => compare_ports C f g a k w b (p x) (q x)).trans ?_
  rw [← mul_sum,localLoss,mul_assoc (16*pathFactor B^2)]
  exact mul_le_mul_of_nonneg_left (sum_local C _ _ _) (by positivity)

theorem extend_cost (f : X → ℝ) (g : RangeOK B N J) (a : Ample B)
    (k : j ≤ J) (w : 2*r+16 ≤ B^j) (b : 16 ≤ R)
    (v : H+1 ≤ 2*r) (p : ∀ x, port C B J R H O x (s x)) :
    G.energy ∅ (f ∘ s) ≤ (8*localLoss B j r R)*G.energy O f := by
  let u := fun x => charge G O f x (radius B j r R)
  have h (x) : 0 ≤ u x := charge_nonneg ..
  have d (e : Bond X) (m : e ∈ G.edges) :
      e.cost ∅ (f ∘ s) ≤ 16*pathFactor B^2*(u e.x + u e.y) := by
    have q : G.dist e.x e.y ≤ 1 := by simpa [G.self] using (G.step e.x e m).2
    simp only [Bond.cost,notMem_empty,not_false_eq_true,and_self,ite_true,comp_apply]
    exact (compare_ports C f g a k w b
      (port_mono C (p e.x) (G.self _).le (by omega))
      (port_mono C (p e.y) q (by omega))).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (h e.y)) (by positivity))
  refine (sum_le_sum d).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((Probe.sum_ends G u h).trans
    (mul_le_mul_of_nonneg_left (sum_local C _ _ _) (by norm_num))) (by positivity)).trans_eq ?_
  unfold localLoss
  ring

theorem extension (g : RangeOK B N J) (a : Ample B) (k : j ≤ J)
    (w : 2*r+16 ≤ B^j) (b : 16 ≤ R) (v : H+1 ≤ 2*r)
    (l : Frequent G r H (blocked C B J R O)) :
    ∃ s : X → X, (∀ x, port C B J R H O x (s x)) ∧
      ∀ f, G.energy ∅ (f ∘ s) ≤ (8*localLoss B j r R)*G.energy O f := by
  have := g.atScale k
  choose s p using port_exists C g (show 4*r < N by omega) l
  exact ⟨s,p,fun f => extend_cost C f g a k w b v p⟩

end Gap

end PD3
