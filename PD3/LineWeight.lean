module

public import PD3.AffineWindow

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind
variable {s d η : ℝ} {k j n r m : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def slope (d : ℝ) (x : ℝ) := d * (6*x-2)

def lineWeight (d : ℝ) (k j : ℕ) :=
  if j ≤ k then slope d ((j:ℝ)/((k:ℝ)+1)) else 0

theorem line_moments (k : ℕ) (d : ℝ) :
    (∑ i ∈ range k, lineWeight d k (i+1)) = k*d ∧
    (∑ i ∈ range k, lineWeight d k (i+1) * (i:ℝ)) = d*(k*(k-1:ℝ)) := by
  have a (i : ℕ) (z : i ∈ range k) : lineWeight d k (i+1) =
      d*(6/((k:ℝ)+1) * ((i:ℝ)+1) - 2) := by
    rw [lineWeight,ite_eq_left (show i+1 ≤ k from mem_range.mp z),slope,Nat.cast_add,Nat.cast_one]
    ring
  constructor
  · rw [sum_congr rfl a]
    simp only [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,card_range,
      sum_first,nsmul_eq_mul]
    field_simp
    ring
  have b (i : ℕ) (z : i ∈ range k) : lineWeight d k (i+1) * (i:ℝ) =
      d*(6/((k:ℝ)+1)*((i:ℝ)*((i:ℝ)+1)) - 2*i) := by rw [a i z]; ring
  rw [sum_congr rfl b]
  simp only [← mul_sum,sum_sub_distrib,sum_product,sum_first]
  field_simp
  ring

theorem line_coeff (h : 2 ≤ k) (d : ℝ) :
    mixZ k (lineWeight d k) = 0 ∧ mixT k (lineWeight d k) = d := by
  obtain ⟨a,b⟩ := line_moments k d
  have z : 1 < (k:ℝ) := by exact_mod_cast h
  have t : 0 < k * (k-1:ℝ) := mul_pos (by linarith) (by linarith)
  constructor
  · have w (i : ℕ) : (k:ℝ)-(i+1:ℝ) = ((k:ℝ)-1)-i := by ring
    simp only [mixZ,← mul_div_assoc,← Finset.sum_div,w,mul_sub,sum_sub_distrib,
      ← sum_mul,a,b]
    ring
  simp only [mixT,← mul_div_assoc,← Finset.sum_div,b,mul_div_cancel_right₀ _ t.ne']

theorem line_exact (S : Finset I) (d : ℝ) (y : I → ℝ) :
    (shuffle S).E (fun σ => moment S (lineWeight d S.card) σ y) = d * T S y ^ 2 := by
  by_cases b : 2 ≤ S.card
  · rw [weight_mean S _ _ b,(line_coeff b d).1,(line_coeff b d).2,zero_mul,zero_add]
  rcases (show S.card = 0 ∨ S.card = 1 by omega) with a|a
  · rw [card_eq_zero.mp a]; simp [T,moment]
  rw [← Law.const (shuffle S) (d * T S y ^ 2),order_mean,order_mean]
  congr 1
  refine sum_congr rfl fun σ h => ?_
  obtain ⟨i,rfl⟩ := card_eq_one.mp a
  have f : orbitIn univ σ i = {i} := Subset.antisymm
    (orbit_subset h (mem_singleton_self _)) (singleton_subset_iff.mpr (self_mem _ (mem_univ _)))
  have u : kernel σ i i = 1 := ind_true ⟨0,rfl⟩
  simp only [T,moment,sum_singleton,card_singleton,f,u,lineWeight,le_refl,
    ite_true,slope,Nat.cast_one]
  ring

def totalAt (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) (ω : Ω) :=
  (batch I (Point 3 n)).E (fun y => T (liveSet s n ω r y) (entries s n ω y) ^ 2)

def markTotal (s : ℝ) (n r m : ℕ) :=
  ∫ ω, totalAt (Fin m) s n r ω ∂law 3 s

variable (I) in
theorem mixAt_line (s : ℝ) (n r : ℕ) (d : ℝ) (ω : Ω) :
    mixAt s n r (byCard (I := I) (lineWeight d)) ω = d * totalAt I s n r ω := by
  simp only [mixAt,byCard,line_exact,Law.const_mul,totalAt]

theorem line_bound (b : |d| ≤ 1/8) (k j : ℕ) : |lineWeight d k j| ≤ 1 := by
  rw [lineWeight]
  split
  · rename_i h
    have y : (j:ℝ)/((k:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr
      ((Nat.cast_le.mpr h).trans (le_add_of_nonneg_right zero_le_one))
    have a : 0 ≤ (j:ℝ)/((k:ℝ)+1) := by positivity
    rw [slope,abs_mul]
    refine (mul_le_mul b (show |6*((j:ℝ)/((k:ℝ)+1))-2| ≤ 8 by
      rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  simp

variable (I) in
theorem totalAt_int (hs : 0 < s) (n r : ℕ) :
    Integrable (totalAt I s n r) (law 3 s) := by
  have a := mix_int hs (W := byCard (I := I) (lineWeight (1/8)))
    (fun S => line_bound (by norm_num) S.card) n r
  have b := a.const_mul 8
  convert b using 1
  ext ω
  rw [mixAt_line]
  ring

theorem markTotal_nonneg (s : ℝ) (n r m : ℕ) : 0 ≤ markTotal s n r m :=
  integral_nonneg (fun _ => Law.nonneg_E _ (fun _ => sq_nonneg _))

theorem slope_mean (hs : 0 < s) (n : ℕ) (d : ℝ) :
    expected s n (slope d) = d * tiltCost s n := by
  have a (ω) : weighted s n (slope d) ω =
      d*(6*weighted s n id ω - 2*Phi s n ω) := by
    unfold weighted slope Phi
    rw [mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [id]; ring
  rw [expected]
  simp only [a]
  rw [integral_const_mul,integral_sub ((weighted_int hs n id).const_mul 6)
    ((Phi_integrable hs n).const_mul 2),integral_const_mul,integral_const_mul]
  rfl

theorem slope_upper (p : 0 < η) (h : |d| ≤ 1 / envelope η) :
    GridUpper (slope d) (lineWeight d) η 6 0 := by
  have a := envelope_ge p
  have y : 0 < envelope η := by linarith
  have g := h.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8) (by linarith))
  refine ⟨?_,line_bound g,?_⟩
  · intro x z
    rw [slope,abs_mul]
    refine (mul_le_mul h (show |6*x-2| ≤ envelope η by
      unfold envelope
      rw [abs_le]
      constructor <;> linarith [z.1,z.2]) (abs_nonneg _) (by positivity)).trans_eq
        (one_div_mul_cancel y.ne')
  intro k j v w x _
  have l : 0 < (k:ℝ) := Nat.cast_pos.mpr (v.trans_le w)
  have c : (j:ℝ) / k ≤ 1 := (div_le_one l).mpr (Nat.cast_le.mpr w)
  have f : |(j:ℝ)/k-j/((k:ℝ)+1)| ≤ 1/(k+1:ℝ) := by
    rw [show (j:ℝ)/k-j/((k:ℝ)+1) = (j/(k:ℝ))/((k:ℝ)+1) by field_simp; ring,
      abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right c (by positivity)
  rw [lineWeight,ite_eq_left w,add_zero,← sub_le_iff_le_add',
    show slope d x - slope d ((j:ℝ)/((k:ℝ)+1)) = d * (6 * (x-j/((k:ℝ)+1))) by
      unfold slope; ring]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 6 by norm_num)]
  refine (mul_le_of_le_one_left (by positivity) (g.trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_left ((abs_sub_le ..).trans (add_le_add le_rfl f)) (by norm_num))

end Marks

end PD3
