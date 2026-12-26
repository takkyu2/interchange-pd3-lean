module

public import PD3.Increment
public import Specification

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open ProbabilityTheory

variable {p : ℕ → ℝ} {K : ℝ}

theorem offset_floor (hp : ∀ i, 0 ≤ p i) (i : ℕ) (d : Fin 3) :
    (d.val:ℝ) ≤ offset p i d := le_add_of_nonneg_right (sum_nonneg fun _ _ => hp _)

theorem offset_pos (hp : ∀ i, 0 ≤ p i) (i : ℕ) (d : Fin 3) :
    0 ≤ offset p i d := (Nat.cast_nonneg _).trans (offset_floor hp ..)

theorem in_piece (hp : ∀ i, 0 ≤ p i) (i : ℕ) (u : unitInterval) :
    p i * (u:ℝ) ∈ Set.Icc (0:ℝ) (p i) :=
  ⟨mul_nonneg (hp _) u.property.1, mul_le_of_le_one_right (hp _) u.property.2⟩

theorem offset_bound (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (i : ℕ)
    (u : unitInterval) (d : Fin 3) : offset p i d + p i * (u:ℝ) ≤ (d.val:ℝ) + 1 := by
  have q := hs.summable.sum_le_tsum (range (i+1)) (fun j _ => hp j)
  rw [hs.tsum_eq] at q
  rw [sum_range_succ] at q
  unfold offset
  linarith [(in_piece hp i u).2]

theorem offset_separated (hp : ∀ i, 0 ≤ p i) {i j : ℕ} (h : i < j)
    (u : unitInterval) (d : Fin 3) : offset p i d + p i * (u:ℝ) ≤ offset p j d := by
  have q : ∑ r ∈ range (i+1), p r ≤ ∑ r ∈ range j, p r :=
    sum_le_sum_of_subset_of_nonneg (range_mono h) fun r _ _ => hp r
  rw [sum_range_succ] at q
  unfold offset
  linarith [(in_piece hp i u).2]

theorem directions {d e : Fin 3} (h : d < e) : (d.val:ℝ)+1 ≤ e.val := by
  exact_mod_cast (show d.val+1 ≤ e.val from h)

theorem other_axis {d e : Fin 3} {a b x y : ℝ} (hne : d ≠ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : (d.val:ℝ) ≤ a) (hb : (e.val:ℝ) ≤ b)
    (hh : a+x ≤ (d.val:ℝ)+1) (hg : b+y ≤ (e.val:ℝ)+1) :
    covariance (incr a x) (incr b y) wiener = 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact incr_disjoint ((Nat.cast_nonneg _).trans ha) hx hy (hh.trans ((directions h).trans hb))
  rw [covariance_comm]
  exact incr_disjoint ((Nat.cast_nonneg _).trans hb) hy hx (hg.trans ((directions h).trans ha))

theorem pieces_cov (hp : ∀ i, 0 ≤ p i) (i j : ℕ) (u v : unitInterval) (d : Fin 3) :
    covariance (incr (offset p i d) (p i*u)) (incr (offset p j d) (p j*v)) wiener =
      (if i = j then p i * min (u:ℝ) (v:ℝ) else 0) := by
  split
  next h =>
    subst j
    rw [incr_equal_start (offset_pos hp ..) (in_piece hp i u).1 (in_piece hp i v).1,
      mul_min_of_nonneg _ _ (hp i)]
  next h =>
    rcases lt_or_gt_of_ne h with h|h
    · exact incr_disjoint (offset_pos hp ..) (in_piece hp i u).1 (in_piece hp j v).1
        (offset_separated hp h u d)
    rw [covariance_comm]
    exact incr_disjoint (offset_pos hp ..) (in_piece hp j v).1 (in_piece hp i u).1
      (offset_separated hp h v d)

theorem process_gaussian (K : ℝ) (hp : ∀ i, 0 ≤ p i) :
    IsGaussianProcess (scalarProcess K p) wiener :=
  gaussian_increment_contrast K
    (fun a : ℕ × unitInterval × Fin 3 => offset p a.1 a.2.2)
    (fun a => (a.2.2.val:ℝ)) (fun a => p a.1 * (a.2.1:ℝ))
    (fun _ => offset_pos hp ..) (fun _ => Nat.cast_nonneg _) (fun _ => (in_piece hp ..).1)

theorem coordinate_formula (K : ℝ) (p : ℕ → ℝ) (i : ℕ) (u : unitInterval) (d : Fin 3) :
    coordinate K p i u d = fun w => Real.sqrt K *
      (incr (offset p i d) (p i * u) w - (p i * u) * incr d.val 1 w) := rfl

theorem coordinate_mean (K : ℝ) (hp : ∀ i, 0 ≤ p i) (i : ℕ) (u : unitInterval) (d : Fin 3) :
    (∫ w, coordinate K p i u d w ∂wiener) = 0 := by
  have h := (in_piece hp i u).1
  have a := offset_pos hp i d
  have b := Nat.cast_nonneg (α := ℝ) d.val
  rw [coordinate_formula,integral_const_mul,integral_sub ((incr_mem a h).integrable one_le_two)
    (((incr_mem b zero_le_one).integrable one_le_two).const_mul _),
    integral_const_mul,incr_mean a h,incr_mean b zero_le_one]
  ring

theorem coordinate_cov (hK : 0 ≤ K) (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (i j : ℕ) (u v : unitInterval) (d e : Fin 3) :
    covariance (coordinate K p i u d) (coordinate K p j v e) wiener = cov K p i j u v d e := by
  have h := (in_piece hp i u).1
  have g := (in_piece hp j v).1
  have a := offset_pos hp i d
  have b := offset_pos hp j e
  have c := Nat.cast_nonneg (α := ℝ) d.val
  have f := Nat.cast_nonneg (α := ℝ) e.val
  have ha := offset_bound hp hs i u d
  have hb := offset_bound hp hs j v e
  have hd := offset_floor hp i d
  have he := offset_floor hp j e
  rw [coordinate_formula,coordinate_formula,covariance_const_mul_left,
    covariance_const_mul_right,← mul_assoc, Real.mul_self_sqrt hK,
    covariance_fun_sub_fun_sub (incr_mem a h) ((incr_mem c zero_le_one).const_mul (p i*u))
      (incr_mem b g) ((incr_mem f zero_le_one).const_mul (p j*v)),
    covariance_const_mul_right,covariance_const_mul_left,covariance_const_mul_left,
    covariance_const_mul_right]
  unfold cov
  split
  next hde =>
    subst e
    rw [pieces_cov hp,incr_nested c h hd ha,
      covariance_comm (X := incr d.val 1) (Y := incr (offset p j d) _),
      incr_nested c g he hb,incr_nested c zero_le_one le_rfl le_rfl]
    ring
  next hde =>
    rw [other_axis hde h g hd he ha hb, other_axis hde h zero_le_one hd le_rfl ha le_rfl,
      other_axis hde zero_le_one g le_rfl he le_rfl hb,
      other_axis hde zero_le_one zero_le_one le_rfl le_rfl le_rfl le_rfl]
    ring

theorem gaussian_description (hK : 0 ≤ K) : GaussianDescription K :=
  fun _ hp hs => ⟨process_gaussian K hp,coordinate_mean K hp,coordinate_cov hK hp hs,
    endpoint_sum K hs⟩

end PD3
