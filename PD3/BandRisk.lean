module

public import PD3.BandPrices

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

open Canopy Wind
variable {B k J : ℕ} {δ u : ℝ}

open Probe.Layout
variable {ρ : ℝ}

variable {f g : ℕ → ℝ}

theorem rapid_sum (x : Rapid f) (y : Rapid g) : Rapid (fun n => f n + g n) := by
  intro k
  filter_upwards [x (k+1),y (k+1)] with n u v
  have s := sideR_pos n
  apply le_of_mul_le_mul_right _ s
  rw [mul_assoc,← pow_succ,one_mul]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg s.le _)).trans
  rw [add_mul]
  linarith only [u,v,sideR_ge n]

theorem rapid_threshold : Rapid (fun n => exp (-tests n)) := by
  simpa only [one_mul] using rapid_log_square zero_lt_one (Eventually.of_forall tests_lower)

theorem rapid_invalid (hs : 0 < s) (hd : 0 < δ) : Rapid (invalid s δ) :=
  rapid_sum ((rapid_marks hd).prod ((mod_const 8).mul mod_volume))
    ((rapid_marks (by positivity : 0 < 32*s)).prod mod_volume)

theorem rapid_depth (B R : ℕ) (x : ℝ) :
    Rapid (fun n => depthCost B R (side n) (testLevel n) x) := by
  have t := (mod_side.pow 3).add
    ((((mod_const 2).mul (bound_reach B R)).add (mod_const 1)).pow 3)
  exact (rapid_half.prod (mod_const x)).prod t

theorem rapid_risk (B m : ℕ) (hs : 0 < s) (hd : 0 < δ) :
    Rapid (risk B m s δ) := by
  have e := rapid_invalid hs hd
  have p := rapid_sum (e.right (((mod_const 2).mul
    (((mod_const 1).add (active_small s).moderate).mul mod_volume)).pow 2))
    (rapid_volume.prod (mod_const 16))
  have u := rapid_sum (p.prod (mod_const 8)) (e.right ((ceiling_rate B m s).moderate.pow 2))
  exact rapid_sum ((rapid_depth B (B^m) 1).prod (hazard_bound B m hs)) (u.prod mod_volume)

theorem tiny (h : Rapid f) : ∀ᶠ n in atTop, ∀ a : ℝ, 1000 ≤ a → a ≤ sideR n →
    Size a (f n) (-100) := by
  filter_upwards [h 100] with n u
  intro a b t
  have p : 0 < a := lt_of_lt_of_le (by norm_num) b
  refine ⟨le_trans (by norm_num) b,?_⟩
  rw [show (-100:ℤ) = -↑(100:ℕ) from rfl,zpow_neg,zpow_natCast,← one_div,
      le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le t _) (abs_nonneg _)).trans u


def AboveLogs (F : ℕ → ℝ → Prop) :=
  ∃ q : ℕ, ∀ᶠ n in atTop, ∀ a : ℝ, logSide n ^ q ≤ a → F n a

theorem AboveLogs.both {F G : ℕ → ℝ → Prop} (h : AboveLogs F) (q : AboveLogs G) :
    AboveLogs (fun n a => F n a ∧ G n a) := by
  obtain ⟨i,h⟩ := h
  obtain ⟨j,q⟩ := q
  refine ⟨max i j,?_⟩
  filter_upwards [logSide_top.eventually (eventually_ge_atTop 1),h,q] with n l u v
  intro a z
  exact ⟨u a ((pow_le_pow_right₀ l (le_max_left ..)).trans z),
    v a ((pow_le_pow_right₀ l (le_max_right ..)).trans z)⟩

theorem AboveLogs.slow (h : Polylog f) : AboveLogs (fun n a => |f n| ≤ a) := by
  obtain ⟨q,z⟩ := h
  exact ⟨q,z.mono fun _ y _ b => y.2.trans b⟩

def prerequisites (B m : ℕ) (s : ℝ) (E : Levels) (n : ℕ) (a : ℝ) :=
  |(1000:ℝ)| ≤ a ∧ |2*tests n| ≤ a ∧ |128*s + 2*tests n| ≤ a ∧
    |(spanLength B m s n:ℝ)| ≤ a ∧ |capacity E (testLevel n)| ≤ a ∧
    |32*s/thinning n| ≤ a ∧
    |anchorLoss B (Wind.offset m (testLevel n)) (B^m) (spanRadius B m n)
      (fineLevel n) (32*s/thinning n) (thinning n)| ≤ a ∧ |primary B m s n + 2| ≤ a

theorem thresholds (B m : ℕ) (hs : 0 < s) (E : Levels) :
    AboveLogs (prerequisites B m s E) := by
  have x := (slow_const 2).mul tests_small
  have z := anchor_small (offset_small B m) (width_small B (B^m)) fine_small
    (active_small s) inv_thin (B^m)
  exact .both (.slow (slow_const 1000)) (.both (.slow x)
    (.both (.slow ((slow_const (128*s)).add x)) (.both (.slow (span_rate B m hs))
    (.both (.slow (cap_small E)) (.both (.slow (active_small s))
    (.both (.slow z) (.slow ((primary_small B m hs).add (slow_const 2)))))))))


end CurrentBand
end Gap

end PD3
