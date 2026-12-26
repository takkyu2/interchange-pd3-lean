module

public import PD3.ShellSample

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Moving

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j k r R : ℕ} (C : Chart 3 N G)


variable {ι : Type} {T : Finset ι} {y : ι → X} {A : ℕ}

def Top (N J : ℕ) := 2*(2^J-1) < N ∧ N ≤ 4*2^J

theorem top_exists (n : 0 < N) : ∃ J, Top N J := by
  have h : ∃ i, N ≤ 4*2^i :=
    ⟨N,(Nat.lt_two_pow_self (n := N)).le.trans (Nat.le_mul_of_pos_left _ (by decide))⟩
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  cases e : Nat.find h with
  | zero => simp [n]
  | succ j =>
    have l := Nat.find_min h (show j < Nat.find h by omega)
    rw [pow_succ]
    omega

theorem vol_lower (t : Top N J) : N^3 ≤ 64*(box (2^J-1)).card := by
  rw [box_card,show 64 = 4^3 by decide,← mul_pow]
  have p : 0 < (2:ℕ)^J := by positivity
  exact Nat.pow_le_pow_left (t.2.trans (by omega)) _

omit [DecidableEq X] in
theorem level_mass (f : X → ℝ) (t : Top N J) (h : ∀ y, 0 ≤ f y) (x : X) :
    vol X * level C f J x ≤ 64 * ∑ y, f y := by
  let T := box (2^J-1)
  let p := fun z => C.proj (C.root x + z)
  have b : ∑ z ∈ T, f (p z) ≤ ∑ y, f y := by
    classical
    rw [← sum_image (f := f) (g := p) (box_inj C t.1 _)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => h _
  have q : vol X ≤ 64*(T.card:ℝ) := by
    rw [C.vol_eq]
    exact_mod_cast vol_lower t
  have a : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr (box_has _)
  change vol X * ((∑ z ∈ T, f (p z)) / T.card) ≤ _
  refine (mul_le_mul_of_nonneg_right q (div_nonneg (sum_nonneg fun _ _ => h _) a.le)).trans ?_
  rw [mul_assoc,mul_div_cancel₀ _ a.ne']
  exact mul_le_mul_of_nonneg_left b (by norm_num)

omit [Fintype X] in
theorem full (f : X → ℝ) (x : X) (r : ℕ) : charge G ∅ f x r ≤ G.energy ∅ f := by
  exact sum_le_sum fun e _ => mul_le_of_le_one_left (e.cost_nonneg _ _) (ind_mem _).2

theorem top_compare (f : X → ℝ) (t : Top N J) (x y : X) :
    (level C f J x - level C f J y)^2 ≤ 2304 * G.energy ∅ f / N := by
  let m := (box (2^J-1)).card
  let E := G.energy ∅ f
  have p : 0 < (m:ℝ) := by exact_mod_cast card_pos.mpr (box_has _)
  have n : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt t.1
  have q : (N:ℝ)^3 ≤ 64*m := by exact_mod_cast vol_lower t
  have e : 0 ≤ E := G.nonneg _ _
  have g := shift_diff C f t.1 ((C.height x).symm.tri (C.height y)) le_rfl
  have l : |level C f J x - level C f J y| ≤
      3*((N+N:ℝ)*Real.sqrt (E/m)) := by
    push_cast at g
    exact g.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (full ..) p.le))
      (by positivity)) (by norm_num))
  have b := pow_le_pow_left₀ (abs_nonneg _) l 2
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at b
  apply b.trans
  change _ ≤ 2304*E/N
  field_simp
  linarith only [mul_le_mul_of_nonneg_right q e]

def resistanceLoss (J : ℕ) : ℝ := 864*J^2+6912

include C in
theorem resistance (f : X → ℝ) (t : Top N J) (x y : X) :
    (f x - f y)^2 ≤ resistanceLoss J * G.energy ∅ f := by
  let E := G.energy ∅ f
  have d (z : X) : (f z - level C f J z)^2 ≤ (J:ℝ)^2*(144*E) := by
    have h : Thin G ({z} : Finset X) id 1 := by
      intro a r hr
      exact (card_filter_le ..).trans (by simpa using Nat.succ_le_of_lt hr)
    simpa [E] using capacity C f t.1 h
  have p : (1:ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt t.1)
  have l : (level C f J x - level C f J y)^2 ≤ 2304 * E :=
    (top_compare C f t x y).trans (div_le_self (mul_nonneg (by norm_num) (G.nonneg _ _)) p)
  let a := f x - level C f J x
  let b := level C f J x - level C f J y
  let c := level C f J y - f y
  have e : (f x - f y)^2 ≤ 3*(a^2+b^2+c^2) := by
    rw [show f x - f y = a+b+c by unfold a b c; ring]
    linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  apply e.trans
  have r : c^2 ≤ (J:ℝ)^2*(144*E) := by rw [show c^2 = _ from sub_sq_comm ..]; exact d y
  unfold resistanceLoss
  change _ ≤ _ * E
  unfold a b
  linarith only [d x,l,r]

omit [Fintype X] in
theorem local_cost (O : Finset X) (f : X → ℝ) (h : Thin G T y A) (r : ℕ) :
    ∑ i ∈ T, charge G O f (y i) r ≤ (A:ℝ)*(r+1) * G.energy O f := by
  unfold charge Ground.energy
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro e _
  rw [← sum_mul,hits_sum]
  apply mul_le_mul_of_nonneg_right _ (e.cost_nonneg _ _)
  have d : (T.filter fun i => G.dist (y i) e.x ≤ r).card ≤ A*(r+1) := by
    refine le_trans (card_le_card ?_) (h e.x (r+1) (by omega))
    exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans (by omega)⟩
  exact_mod_cast d

end Moving
end Gap

end PD3
