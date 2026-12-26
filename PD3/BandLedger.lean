module

public import PD3.BandRoll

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

variable {ρ c : ℝ} {W : Finset (Point 3 n)}

def legForce (s : ℝ) (T : ℕ) (ω : Ω) (x z : Point 3 n) :=
  ∑ y : Point 3 n, visits n d y.val (history s n ω) z.val * Tent.weight (tor n) T x y

theorem leg_exact (s : ℝ) (T : ℕ) (ω : Ω) (x : Point 3 n) (P : Finset (Point 3 n)) :
    ∑ z ∈ dead (physical s n ω) P, legForce d s T ω x z = smear T (field d s P ω) x := by
  unfold legForce smear field
  rw [sum_comm]
  simp_rw [sum_mul]

theorem leg_major (j : 0 < T) (s : ℝ) (ω : Ω) (x : Point 3 n) :
    ∑ z, |legForce d s T ω x z| ≤
    smear T (fun y => 2 * rings (y.val,d) (history s n ω)) x := by
  unfold legForce
  apply le_trans (sum_le_sum (s := univ) fun z _ => abs_sum_le_sum_abs _ _)
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have a := (Tent.weight_bound j x y (G := tor n)).1
  simp_rw [abs_mul,abs_of_nonneg a]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (col_visits d (history_support s n ω) y) a

theorem sum_internal_sq {X : Type} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) (g : X → ℝ) :
    (∑ C ∈ internal σ ∅, (∑ x ∈ C, g x)^2) ≤ (∑ x, |g x|)^2 := by
  have e : ∑ C ∈ internal σ ∅, ∑ x ∈ C, |g x| = ∑ x, |g x| := by
    rw [internal_sum,no_pins]
  rw [_root_.sq,← e,mul_sum]
  apply sum_le_sum
  intro C h
  have a := abs_sum_le_sum_abs g C
  have b := a.trans (single_le_sum (f := fun D : Finset X => ∑ x ∈ D, |g x|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) h)
  rw [← sq_abs,_root_.sq]
  exact mul_le_mul b a (abs_nonneg _) ((abs_nonneg _).trans b)

def faceCost (s : ℝ) (n T : ℕ) (ω : Ω) :=
  (T:ℝ)^2 * ∑ y : Point 3 n, (2*rings (y.val,d) (history s n ω))^2

theorem leg_bound (j : 0 < T) (q : 16*T ≤ side n) (s : ℝ) (ω : Ω) :
    ∑ x, (∑ z, |legForce d s T ω (x : Point 3 n) z|)^2 ≤ faceCost d s n T ω :=
  (sum_le_sum (s := univ) fun x _ =>
    pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (leg_major d j s ω x) 2).trans
    (band_square j q _)

theorem coarse_band (j : 0 < T) (q : 16*T ≤ side n) (s : ℝ) (ω : Ω)
    (P : Finset (Point 3 n)) : total d s P T ω ≤ faceCost d s n T ω := by
  apply le_trans _ (leg_bound d j q s ω)
  refine sum_le_sum fun x _ => ?_
  change smear T (field d s P ω) x ^ 2 ≤ _
  rw [← leg_exact,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => abs_nonneg _))


def paid (s ρ : ℝ) (W : Finset (Point 3 n)) (T : ℕ) (ω : Ω) :=
  (chooseSet (Point 3 n) ρ).E fun P => total d s (W ∪ P) T ω

theorem paid_sum (s ρ : ℝ) (W : Finset (Point 3 n)) (T : ℕ) (ω : Ω) :
    paid d s ρ W T ω =
      ∑ x, (chooseSet (Point 3 n) ρ).E fun P => smear T (field d s (W ∪ P) ω) x ^ 2 :=
  Law.sum _ _ (fun x P => smear T (field d s (W ∪ P) ω) x ^ 2)

theorem real_debit (h : ρ ∈ Set.Icc 0 1) (r : 0 ≤ c)
    (a : 4*(W.card:ℝ)^2*(1+c) ≤ ρ*V n) (u : (W.card:ℝ)^2 ≤ V n)
    (j : 0 < T) (q : 16*T ≤ side n) (s : ℝ) (ω : Ω) :
    V n * paid d s ρ (∅ : Finset (Point 3 n)) T ω ≤
      4 * (∑ y, paid d s ρ (W.image (slide y)) T ω) +
      4*(V n)^2*Real.exp (-c)*faceCost d s n T ω := by
  rw [← vol_eq] at a u
  have v := V_pos n
  have b := sum_le_sum (s := univ) fun x _ =>
    shift_compare h slide_left r a u (physical s n ω) (legForce d s T ω x)
  simp only [leg_exact,vol_eq,sum_add_distrib,← mul_sum] at b
  simp only [paid_sum,empty_union]
  rw [sum_comm (s := univ) (t := univ)]
  refine b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact (sum_le_sum fun _ _ => sum_internal_sq _ _).trans (leg_bound d j q s ω)

theorem paid_int (hs : 0 < s) (ρ : ℝ) (j : 0 < T) (W : Finset (Point 3 n)) :
    Integrable (paid d s ρ W T) (law 3 s) ∧
    (∫ ω, paid d s ρ W T ω ∂law 3 s) = average d W s ρ T := by
  let μ := chooseSet (Point 3 n) ρ
  have e (P : Finset (Point 3 n)) (_ : P ∈ univ) :=
    (total_int d (W ∪ P) hs j).const_mul (μ.mass P)
  refine ⟨integrable_finsetSum _ e,?_⟩
  unfold paid Law.E
  rw [integral_finsetSum _ e]
  simp only [integral_const_mul]
  rfl

theorem face_int (hs : 0 < s) (n T : ℕ) :
    Integrable (faceCost d s n T) (law 3 s) ∧
    (∫ ω, faceCost d s n T ω ∂law 3 s) ≤ (T:ℝ)^2 * (V n * (4 * clockMom s 2)) := by
  have e (y : Point 3 n) (_ : y ∈ univ) :
      Integrable (fun ω => (2*rings (y.val,d) (history s n ω))^2) (law 3 s) := by
    simp only [mul_pow]
    exact (clock_mom d hs y 2).1.const_mul _
  refine ⟨(integrable_finsetSum _ e).const_mul _,?_⟩
  unfold faceCost
  rw [integral_const_mul,integral_finsetSum _ e]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have b (y : Point 3 n) :
      (∫ ω, (2*rings (y.val,d) (history s n ω))^2 ∂law 3 s) ≤ 4 * clockMom s 2 := by
    simp only [mul_pow,integral_const_mul]
    rw [show (2:ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left (clock_mom d hs y 2).2 (by norm_num : (0:ℝ) ≤ 4)
  refine (sum_le_sum (s := univ) fun y _ => b y).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact congrArg (· * _) (vol_eq n)



theorem unpin (hs : 0 < s) (h : ρ ∈ Set.Icc 0 1) (r : 0 ≤ c)
    (a : 4*(W.card:ℝ)^2*(1+c) ≤ ρ*V n) (u : (W.card:ℝ)^2 ≤ V n)
    (j : 0 < T) (q : 16*T ≤ side n) :
    average d (∅ : Finset (Point 3 n)) s ρ T ≤
      4 * average d W s ρ T + 16 * (V n)^2 * (T:ℝ)^2 * clockMom s 2 * Real.exp (-c) := by
  have v := V_pos n
  have i (y : Point 3 n) (_ : y ∈ univ) := (paid_int d hs ρ j (W.image (slide y))).1
  have e := paid_int d hs ρ j (∅ : Finset (Point 3 n))
  have f := face_int d hs n T
  have z := integral_mono (e.1.const_mul (V n))
    (((integrable_finsetSum _ i).const_mul 4).add
      (f.1.const_mul (4*(V n)^2*Real.exp (-c)))) (real_debit d h r a u j q s)
  simp only [Pi.add_apply] at z
  rw [integral_const_mul,e.2,integral_add ((integrable_finsetSum _ i).const_mul 4)
    (f.1.const_mul (4*(V n)^2*Real.exp (-c))),integral_const_mul,integral_const_mul,integral_finsetSum _ i] at z
  simp only [(paid_int d hs ρ j _).2,slide_mean d hs q,sum_const,nsmul_eq_mul,card_univ] at z
  rw [show (Fintype.card (Point 3 n):ℝ) = V n from vol_eq n] at z
  apply le_of_mul_le_mul_left _ v
  exact z.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left f.2 (by positivity))).trans_eq
    (by ring))


end CurrentBand
end Gap

end PD3
