module

public import PD3.MatchToll

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Current Conduct Canopy
set_option synthInstance.maxSize 512
namespace Panel
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H K : ℕ} {x y : X}
  {L p : ℝ} {D : Probe I X} {l m : List I}
  {h : I → Bool} {u : I × X → ℝ} {z : I × X}

open Probe.Layout
variable (D : Probe I X) (f : I → ℝ) (u c : I × X → ℝ) {t : ℝ} {a : I} {δ : ℝ}

theorem scalar_cost (q : 0 < δ) {x : ℝ} (e : |x| ≤ 1) (y : ℝ) :
    |2*x*y| ≤ 1/δ + δ * y^2 := by
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num))
    (abs_nonneg _)).trans ?_
  rw [← sub_le_iff_le_add,le_div_iff₀ q]
  nlinarith [sq_nonneg (δ*|y|-1),show (δ*|y|)^2 = δ^2*y^2 by rw [mul_pow,sq_abs]]

theorem paid_cost (q : 0 < δ) (e : ∀ i, |f i| ≤ 1) (z : I × X) :
    |(D.p z.1).E (fun b => D.bias f z (branch D b z) ^ 2 +
      2 * D.bias f z (branch D b z) * (u (branch D b z) - u z))| ≤
      1 + 1/δ + δ * D.heatAt u z := by
  rw [← one_bit D z (fun y => D.bias f z y ^ 2 + 2*D.bias f z y*(u y - u z)),
    Probe.heatAt,← Law.const_mul,← (joint D.p).const (1 + 1/δ),← Law.add]
  refine (Resol.abs_average _ _).trans (Law.mono _ fun w => (abs_add_le ..).trans ?_)
  have g := bias_le D f e z (D.bare.perm w z)
  rw [abs_pow,add_assoc]
  exact add_le_add (by simpa using pow_le_pow_left₀ (abs_nonneg _) g 2)
    (scalar_cost q g _)

theorem earned_cost (q : 0 < δ) (e : ∀ i, |f i| ≤ 1) (z : I × X)
    {r : ℝ} (nn : 0 ≤ r) (a : z ∉ D.unmarked → |u z - t - c z| ≤ r) :
    |earned D f u c t z| ≤ 1 + 1/δ + δ * D.heatAt u z + 2*r := by
  refine (abs_add_le ..).trans (add_le_add (paid_cost D f u q e z) ?_)
  by_cases h : z ∈ D.unmarked
  · rw [realized_eq,ite_eq_left h,mul_zero,zero_mul,abs_zero]
    positivity
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul (mul_le_of_le_one_right (by norm_num) (realized_le D f e z))
    (a h) (abs_nonneg _) (by norm_num)

def gateBill (h : I → Bool) (i : I) := (2 * ∑ x, D.heatAt u (i,x)) +
    if i ∈ unlocked D h then jumpAt D u i ^ 2 else 0

theorem gateBill_nn (i : I) : 0 ≤ gateBill D u h i :=
  add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => D.heat_nonneg u _))
    (by split <;> positivity)

theorem gateBill_sum (v : Thin D h p) :
    (∑ i, gateBill D u h i) ≤ (2 + 4/p)*D.bareWork u := by
  simp only [gateBill,sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [add_mul]
  refine add_le_add ?_ (v.jump_sum u)
  rw [← D.bill_sum u,sum_comm]; exact le_rfl

theorem toll_cost {i₁ : I} (v : Thin D h p) (q : 0 < δ) (e : ∀ i₁, |f i₁| ≤ 1)
    {r : ℝ} (nn : 0 ≤ r) (a : ∀ x, (D.C.edge i₁).Touch x →
      (i₁,x) ∉ D.unmarked → |u (i₁,x) - t - c (i₁,x)| ≤ r) :
    |toll D f u c t i₁| ≤ 2 + 3/δ + 4*r + δ * gateBill D u h i₁ := by
  rw [toll_pair D f u c v]
  refine (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _ |>.trans ?_)
  have d : |2*adjust D f i₁*jumpAt D u i₁| ≤
      1/δ + δ * (if i₁ ∈ unlocked D h then jumpAt D u i₁ ^ 2 else 0) := by
    split
    · exact scalar_cost q (adjust_le D f e i₁) _
    next m =>
      rw [adjust_off D f v m,mul_zero,zero_mul,abs_zero]
      positivity
  have z (x : X) := mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun y => D.heatAt u (i₁,y)) (fun _ _ => D.heat_nonneg u _) (mem_univ x)) q.le
  unfold gateBill
  linarith only [earned_cost D f u c q e _ nn (a _ (Or.inl rfl)),
    earned_cost D f u c q e _ nn (a _ (Or.inr rfl)),d,z (D.C.edge i₁).x,z (D.C.edge i₁).y,
    show 3/δ = 1/δ+1/δ+1/δ by ring]

end Panel
end Gap.Sync

end PD3
