module

public import PD3.SurveySparse

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Wind
open Current Canopy Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  (S : Schedule I X) (p : I → Law Bool) {q t m : ℝ}

variable {b : ℕ} (A : Finset X) (x : X) (Z : SampleSpace I X → Finset (I × X))

def survey (o : SampleSpace I X) : Survey I X := ⟨probe S p A x o,Z o⟩

def screened (o : SampleSpace I X) := slice S.circuit.first (survey S p A x Z o).hiddenRows

theorem screen_test {T : Finset X} {o : SampleSpace I X}
    (c : (survey S p A x Z o).chosen.card ≤ b) (d : T ⊆ screened S p A x Z o) :
    ∃ U ∈ powersetCard (T.card-b) T, markedTest S T U o := by
  let D := survey S p A x Z o
  have a : face S.circuit.first o.1 ⊆ D.P :=
    image_subset_image (fun _ h => mem_insert_of_mem (mem_union_right _ h))
  exact D.many_pass c a d

theorem screen_small (h : 2 ≤ t) {n b : ℕ} (a : n ≤ 2*b) :
    (1:ℝ) ≤ (t^104)^(2*b) * ((1/t)^103)^n := by
  have u : 0 < t := by linarith
  have v : 1 ≤ t := by linarith
  rw [one_div,inv_pow,inv_pow,← div_eq_mul_inv,one_le_div (by positivity)]
  exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ v (by decide : 103 ≤ 104)) _).trans
    (pow_le_pow_right₀ (one_le_pow₀ v) a)

theorem screen_scalar (h : 2 ≤ t) (n b : ℕ) : min 1 ((2:ℝ)^n * (1/t^104)^(n-b)) ≤
    (t^104)^(2*b) * ((1/t)^103)^n := by
  have u : 0 < t := by linarith
  have v : 1 ≤ t := by linarith
  have w := one_le_pow₀ v (n := 104)
  rcases le_total n (2*b) with a|a
  · exact min_le_of_left_le (screen_small h a)
  apply min_le_of_right_le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h n)
    (by positivity)).trans ?_
  have e : n-b+b = n := by omega
  have q : (t^104)^n = (t^104)^(n-b)*(t^104)^b :=
    (congrArg (fun j => (t^104)^j) e).symm.trans (pow_add ..)
  simp only [one_div,inv_pow]
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀
    (by positivity) (by positivity),← mul_pow,← pow_succ',q]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w (by omega)) (by positivity)

variable [Nonempty X]

theorem screened_price (c : ∀ o, (survey S p A x Z o).chosen.card ≤ b)
    (a : Levels) (sp : Finset X → Prop) (h : 2 ≤ t) (dt : a.δ = 1/t^104)
    (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : (S.circuit.deck p).OnePoint a sp)
    (hn : a.N₀ ≤ m) (hv : m ≤ vol X)
    (T : Finset X) (ht : sp T) (hk : Levels.count T.card a.δ ≤ m) :
    (rateLaw X p m).prob (fun o => T ⊆ screened S p A x Z o) ≤
      (t^104)^(2*b) * ((1/t)^103)^T.card := by
  have u := (Law.prob_mem (rateLaw X p m) (fun o => T ⊆ screened S p A x Z o)).2
  have tp : 0 < t := by linarith
  by_cases z : T.card ≤ 2*b
  · exact u.trans (screen_small h z)
  have g : 0 < T.card - b := by omega
  refine le_trans (le_min u ?_) (screen_scalar h T.card b)
  refine ((rateLaw X p m).prob_le_sum (powersetCard (T.card-b) T)
    (fun U => markedTest S T U) (fun o d => screen_test S p A x Z (c o) d)).trans ?_
  have f (U) (hu : U ∈ powersetCard (T.card-b) T) :
      (rateLaw X p m).prob (markedTest S T U) ≤ a.δ^(T.card-b) := by
    obtain ⟨s,e⟩ := mem_powersetCard.mp hu
    rw [marked_price]
    apply ((S.circuit.deck p).sparse_subtest a sp size few one hn hv T ht hk U s).trans
    rw [e]
    apply pow_le_pow_left₀ (div_nonneg (mul_nonneg (half_pos a.pos).le (Nat.cast_nonneg _))
      (Nat.cast_nonneg _))
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (↑(T.card-b : ℕ):ℝ))]
    have d : (T.card:ℝ) ≤ 2 * (↑(T.card-b : ℕ):ℝ) := by
      exact_mod_cast (show T.card ≤ 2*(T.card-b) by omega)
    linarith only [mul_le_mul_of_nonneg_left d a.pos.le]
  apply (sum_le_sum f).trans
  rw [sum_const,nsmul_eq_mul,dt]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card
    (show powersetCard (T.card-b) T ⊆ T.powerset from fun _ k =>
      mem_powerset.mpr (mem_powersetCard.mp k).1)).trans_eq (card_powerset T)) (by positivity)
end Wind
end Gap

end PD3
