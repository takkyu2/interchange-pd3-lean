module

public import PD3.BandRoam

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Probe Current.Resol Real
variable {a x y z v ε γ K : ℝ} {i j h : ℤ} {A H O r : ℕ}

/-- Keep track of the powers lost in each finite estimate. -/
def Size (a x : ℝ) (i : ℤ) := 2 ≤ a ∧ |x| ≤ a^i

theorem Size.le (b : Size a x i) : x ≤ a^i := (le_abs_self _).trans b.2

theorem Size.base (b : Size a x i) : 1 ≤ a := le_trans (by norm_num) b.1

theorem Size.up (b : Size a x i) (e : i ≤ j) : Size a x j :=
  ⟨b.1,b.2.trans (zpow_le_zpow_right₀ b.base e)⟩

theorem Size.shrink (b : Size a x i) (e : |y| ≤ |x|) : Size a y i := ⟨b.1,e.trans b.2⟩

theorem Size.mul (b : Size a x i) (c : Size a y j) : Size a (x*y) (i+j) := by
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one b.base
  refine ⟨b.1,?_⟩
  rw [abs_mul,zpow_add₀ ha.ne']
  exact mul_le_mul b.2 c.2 (abs_nonneg _) (by positivity)

theorem Size.pow (b : Size a x i) (l : ℕ) : Size a (x^l) (i*l) := by
  refine ⟨b.1,?_⟩
  rw [abs_pow,zpow_mul,zpow_natCast]
  exact pow_le_pow_left₀ (abs_nonneg _) b.2 _

theorem Size.add (b : Size a x i) (c : Size a y j) : Size a (x+y) (max i j+1) := by
  have ha : 0 < a := zero_lt_one.trans_le b.base
  refine ⟨b.1,(abs_add_le _ _).trans ?_⟩
  rw [zpow_add₀ ha.ne',zpow_one]
  exact (add_le_add (b.up (le_max_left i j)).2 (c.up (le_max_right i j)).2).trans
    ((mul_two _).symm.le.trans (mul_le_mul_of_nonneg_left b.1 (by positivity)))

theorem Size.sub (b : Size a x i) (c : Size a y j) : Size a (x-y) (max i j+1) := by
  rw [sub_eq_add_neg]
  exact b.add (c.shrink (abs_neg _).le)

theorem Size.of_bounds (p : 2 ≤ a) (b : 0 ≤ x) (u : x ≤ a^i) :
    Size a x i := ⟨p,by rwa [abs_of_nonneg b]⟩

theorem Size.small (p : 2 ≤ a) (b : 0 ≤ x) (u : x ≤ a) :
    Size a x 1 := Size.of_bounds p b (by simpa)

theorem Size.zero (p : 2 ≤ a) (i : ℤ) : Size a 0 i := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) p
  exact Size.of_bounds p le_rfl (by positivity)

theorem Size.one (p : 2 ≤ a) : Size a 1 0 := Size.of_bounds p zero_le_one (by simp)

theorem Size.two (p : 2 ≤ a) : Size a 2 1 := Size.small p (by norm_num) p

theorem Size.inv (p : 2 ≤ a) (b : a^(-i) ≤ x) : Size a x⁻¹ i := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) p
  have z : 0 < a^(-i) := by positivity
  have t := z.trans_le b
  exact Size.of_bounds p (by positivity) (by
    simpa only [one_div,zpow_neg,inv_inv] using one_div_le_one_div_of_le z b)


theorem Size.div (b : Size a x i) (c : Size a y⁻¹ j) : Size a (x/y) (i+j) := by
  rw [div_eq_mul_inv]
  exact b.mul c

theorem Size.of_zpow (p : 2 ≤ a) (i : ℤ) : Size a (a^i) i := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) p
  exact Size.of_bounds p (by positivity) le_rfl

theorem Size.of_nat (p : 2 ≤ a) (l : ℕ) : Size a (a^l) l := by
  simpa only [zpow_natCast] using Size.of_zpow p l

theorem Size.smaller (b : Size a x i) (h₀ : 0 ≤ y) (e : y ≤ x) : Size a y i :=
  Size.of_bounds b.1 h₀ (e.trans b.le)

theorem Size.restore (h : 1 ≤ y) (e : y ≤ z) (c : Size a (x*z) j) :
    Size a (x*y) j := by
  refine c.shrink ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (zero_le_one.trans h),
    abs_of_nonneg (zero_le_one.trans (h.trans e))]
  exact mul_le_mul_of_nonneg_left e (abs_nonneg _)


end CurrentBand
end Gap

end PD3
