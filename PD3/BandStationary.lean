module

public import PD3.BandCube
public import PD3.AxisLaw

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

variable {e u : Bond3} {w : List Bond3} {x y : Loc} {M R : ℕ}

variable {ω : Ω} {h : n ≤ m}

open ProbabilityTheory

theorem flow_relabel {p : Equiv.Perm Loc} (hp : Translation n p)
    (hw : ∀ e ∈ w, e ∈ bonds 3 n) (M : ℕ) (x : Loc) :
    baseFlow d n M (w.map (bondMap p)) (p x) = baseFlow d n M w x := by
  have h (y : Loc) (e : y ∈ sites 3 n) : p y ∈ sites 3 n :=
    bonds_mem.mp ((hp.mem_bonds (y,d)).mpr (bonds_mem.mpr e))
  unfold baseFlow
  rw [← sum_reindex _ p p.injective h]
  unfold execute
  exact sum_congr rfl fun y _ => by rw [hp.long_iff hw,relabel_visits d hp hw]

def wordTest (n M T : ℕ) (x : Point 3 n) (w : List Bond3) :=
  Tent.coef T * ∑ r ∈ range T, ∑ v ∈ Moving.box r, baseFlow d n M w ((world n).proj (x.val+v)).val

theorem word_exact (q : 16*T ≤ side n) (M : ℕ) (x : Point 3 n) (s : ℝ) (ω : Ω) :
    smear T (clippedField d s n M ω) x = wordTest d n M T x (history s n ω) := by
  rw [cube_rep _ _ q,wordTest]
  simp only [baseFlow_history]

theorem centered_law (hs : 0 < s) (q : 16*T ≤ side n) (M : ℕ) (x : Point 3 n)
    (g : ℝ → ℝ) :
    IdentDistrib (fun ω => g (smear T (clippedField d s n M ω) x))
      (fun ω => g (centerValue d s n M T ω)) (law 3 s) (law 3 s) := by
  obtain ⟨p,hp,h⟩ := local_roll x
  simp only [centerValue,word_exact d q]
  refine Axis.remap_law hs n (bondMap p) (bondMap p).injective
    (fun e he => (hp.mem_bonds e).mpr he) (fun w => g (wordTest d n M T x w))
    (fun w => g (wordTest d n M T (origin n) w)) ?_
  intro w hw
  unfold wordTest
  simp only [← h,flow_relabel d hp hw,origin,zero_add]

theorem point_square_int (hs : 0 < s) (j : 0 < T) (u : 16*T ≤ side n) (M : ℕ)
    (x : Point 3 n) :
    Integrable (fun ω => smear T (clippedField d s n M ω) x ^ 2) (law 3 s) := by
  have h : Measurable (fun ω => smear T (clippedField d s n M ω) x ^ 2) := by
    simp only [word_exact d u]
    exact history_measurable s n (fun w => wordTest d n M T x w ^ 2)
  refine (clip_int d hs j u M).mono' h.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact single_le_sum (f := fun z => smear T (clippedField d s n M ω) z ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ x)

def centralMoment (d : Fin 3) (s : ℝ) (n M T : ℕ) :=
  ∫ ω, centerValue d s n M T ω ^ 2 ∂law 3 s

theorem local_center (hs : 0 < s) (j : 0 < T) (q : 16*T ≤ side n) (M : ℕ) :
    localBand d s n M T = V n * centralMoment d s n M T := by
  have e (x : Point 3 n) :
      (∫ ω, smear T (clippedField d s n M ω) x ^ 2 ∂law 3 s) =
      centralMoment d s n M T :=
    (centered_law d hs q M x (fun z => z^2)).integral_eq
  change (∫ ω, ∑ x, smear T (clippedField d s n M ω) x ^ 2 ∂law 3 s) = _
  rw [integral_finsetSum _ (fun x _ => point_square_int d hs j q M x)]
  simp only [e,sum_const,nsmul_eq_mul,card_univ]
  exact congrArg (· * centralMoment d s n M T) (vol_eq n)


def envelope (s : ℝ) (n T : ℕ) (ω : Ω) :=
  (T:ℝ)^3 * smear T (fun y : Point 3 n => 16 * rings (y.val,d) (history s n ω)^4)
    (origin n)

theorem envelope_four (s : ℝ) (j : 0 < T) (z : 16*T ≤ side n) (M : ℕ) (ω : Ω) :
    centerValue d s n M T ω ^ 4 ≤ envelope d s n T ω := by
  let F := clippedField d s n M ω
  let x := origin n
  have a := smear_square j z F x
  have b := smear_square j z (fun y => (F y)^2) x
  have u (y : Point 3 n) : ((F y)^2)^2 ≤ 16 * rings (y.val,d) (history s n ω)^4 := by
    have i : |F y| ≤ 2 * rings (y.val,d) (history s n ω) :=
      (abs_sum_le_sum_abs ..).trans
        ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans
          (col_visits d (history_support s n ω) y))
    have k := pow_le_pow_left₀ (abs_nonneg _) i 4
    rw [← pow_mul,← (show |F y|^4 = (F y)^4 by rw [show 4 = 2*2 from rfl,pow_mul,pow_mul,sq_abs])]
    norm_num [mul_pow] at k ⊢
    exact k
  change (smear T F x)^4 ≤ _
  rw [show 4 = 2*2 from rfl,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) a 2).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans
  rw [← mul_assoc,← pow_succ]
  unfold envelope
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (u y) (Tent.weight_bound j _ _).1



theorem averaged_four (hs : 0 < s) (j : 0 < T) (z : 16*T ≤ side n) :
    Integrable (envelope d s n T) (law 3 s) ∧
    (∫ ω, envelope d s n T ω ∂law 3 s) ≤ (T:ℝ)^4 * (16 * clockMom s 4) := by
  let c := Tent.weight (tor n) T (origin n)
  have u := fun (y : Point 3 n) (_ : y ∈ univ) =>
    (((clock_mom d hs y 4).1.const_mul 16).mul_const (c y))
  refine ⟨(integrable_finsetSum _ u).const_mul _,?_⟩
  unfold envelope smear
  rw [integral_const_mul,integral_finsetSum _ u]
  have t (y : Point 3 n) :
      (∫ ω, 16*rings (y.val,d) (history s n ω)^4 * c y ∂law 3 s) ≤ 16*clockMom s 4*c y := by
    rw [integral_mul_const,integral_const_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (clock_mom d hs y 4).2 (by norm_num))
      (Tent.weight_bound j _ _).1
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun y _ => t y))
    (by positivity : 0 ≤ (T:ℝ)^3)).trans_eq ?_
  rw [← mul_sum,show ∑ y, c y = T from weights j z _]
  ring


end CurrentBand
end Gap

end PD3
