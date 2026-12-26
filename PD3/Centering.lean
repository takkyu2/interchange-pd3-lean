module

public import PD3.LowModes

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Tent

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N J j k r R : ℕ} (C : Chart 3 N G)

open Moving

def RangeEnd (N J : ℕ) := 16*2^J ≤ N ∧ N ≤ 32*2^J

theorem end_exists (p : 16 ≤ N) : ∃ J, RangeEnd N J := by
  have h : ∃ i, N ≤ 32*2^i :=
    ⟨N,(Nat.lt_two_pow_self (n := N)).le.trans (Nat.le_mul_of_pos_left _ (by decide))⟩
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  cases e : Nat.find h with
  | zero => simpa using p
  | succ j =>
    have z := Nat.find_min h (show j < Nat.find h by omega)
    rw [pow_succ]
    omega

theorem RangeEnd.small (b : RangeEnd N J) : 2*(2^J-1) < N := by
  have t := b.1
  have : 0 < (2:ℕ)^J := by positivity
  omega

theorem RangeEnd.radius (b : RangeEnd N J) (m : Moving.Top N k) {i : ℕ} (p : i ≤ J) :
    16*2^i ≤ N ∧ 2^i ≤ 2^k := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) p
  have := b.1
  have := m.2
  omega

variable {S : Finset X} {t : ℕ}

include C in
omit [DecidableEq X] in
theorem thin (c : S.card ≤ 27*r^3) : Thin G S id (343*r^2) := by
  intro x q h
  rcases le_total r q with b|b
  · exact ((card_filter_le ..).trans c).trans (by
      rw [pow_succ,← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) b)
  have w : S.filter (fun i => G.dist (id i) x ≤ 3*q) ⊆ ball G x (3*q) :=
    fun i e => mem_ball.mpr ((C.symm x i).trans_le (mem_filter.mp e).2)
  refine ((card_le_card w).trans (C.ball_card _ _)).trans ?_
  calc
    _ ≤ (7*q)^3 := Nat.pow_le_pow_left (by omega) _
    _ = 343*q^2*q := by ring
    _ ≤ _ := by gcongr

def centerLoss (t : ℕ) : ℝ := 98784*t^2 + 124416

theorem center_pos (t : ℕ) : 0 ≤ centerLoss t := by unfold centerLoss; positivity

theorem centered (f : X → ℝ) (o : X) (m : Moving.Top N t)
    (c : S.card ≤ 27*r^3) (e : r ≤ N) :
    ∑ x ∈ S, (f x - level C f t o)^2 ≤
      centerLoss t * r^2 * G.energy ∅ f := by
  let B := level C f t
  have a := capacity C f m.1 (thin C c)
  simp only [id_eq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at a
  have n : (1:ℝ) ≤ N := by
    exact_mod_cast Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt m.1)
  have l : (S.card:ℝ) ≤ 27*r^2*N := by
    exact_mod_cast c.trans (by rw [pow_succ,← mul_assoc]; gcongr)
  have y := G.nonneg ∅ f
  have p : (∑ x ∈ S, (B x - B o)^2) ≤ 27*r^2*(2304*G.energy ∅ f) := by
    refine (sum_le_card_nsmul _ _ _ (fun x _ => top_compare C f m x o)).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right l (by positivity : (0:ℝ) ≤ 2304*G.energy ∅ f/N)).trans_eq ?_
    have z : (0:ℝ) < N := by linarith
    field_simp
  have h (x) : (f x - B o)^2 ≤ 2*(f x-B x)^2 + 2*(B x-B o)^2 := by
    linarith only [sq_nonneg (f x - 2 * B x + B o)]
  refine (sum_le_sum (fun x _ => h x)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  unfold centerLoss B at *
  linarith only [a,p]


theorem center_all (f : X → ℝ) (o : X) (m : Moving.Top N t) :
    ∑ x, (f x - level C f t o)^2 ≤ centerLoss t * N^2 * G.energy ∅ f :=
  centered C f o m (by rw [card_univ,C.volume]; omega) le_rfl

omit [DecidableEq X] in
theorem mean_square (f : X → ℝ) (o : X) (m : Moving.Top N t) :
    vol X * (level C f t o)^2 ≤ 64 * ∑ x, f x^2 := by
  have k := level_mass C (fun x => f x^2) m (fun _ => sq_nonneg _) o
  apply le_trans _ k
  apply mul_le_mul_of_nonneg_left _ (by unfold vol; positivity)
  let T := box (2^t-1)
  have e := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ))
    (fun x => f (C.proj (C.root o + x)))
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at e
  have p : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr (box_has _)
  unfold level smooth Grid.avg
  rw [div_pow,div_le_div_iff₀ (by positivity : (0:ℝ) < (T.card:ℝ)^2) p]
  exact (mul_le_mul_of_nonneg_right e p.le).trans_eq (by ring)

omit [Fintype X] in
theorem remove_constant (G : Ground X) (f : X → ℝ) (a : ℝ) :
    G.energy ∅ (fun x => f x - a) = G.energy ∅ f := by
  simp [Ground.energy,Bond.cost]


end Tent
end Gap

end PD3
