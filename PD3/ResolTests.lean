module

public import PD3.ResolDual
public import PD3.WeightOscillation

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l : List I}


open Current.Resol

def Axial (G : Ground X) (N : ℕ) (f : I → ℝ) :=
  ∃ u g : X → X → ℝ, (∀ z, g z z = 1) ∧
    (∀ x y z, (N:ℝ) * |g x z - g y z| ≤ 36 * G.dist x y) ∧
    ∀ i z, f i * g (D.C.edge i).x z = u z (D.C.edge i).y - u z (D.C.edge i).x

def overlay (G : Ground X) (T : ℕ) (σ : X → ℝ) (y : X) :=
  ∑ x, σ x * Tent.weight G T x y

section
variable (C : Chart 3 N G) {T : ℕ} {σ : X → ℝ}
    (hσ : ∀ x, |σ x| ≤ 1) (p : 0 < T)

include C hσ p

omit [DecidableEq X] in
theorem overlay_abs (w : 2*(T-1) < N) (y : X) :
    |overlay G T σ y| ≤ (T:ℝ) := by
  apply (abs_sum_le_sum_abs ..).trans
  have j (x) : |σ x * Tent.weight G T x y| ≤ Tent.weight G T y x := by
    rw [abs_mul,Tent.weight_symmetric C T y x,abs_of_nonneg (Tent.weight_bound p ..).1]
    exact mul_le_of_le_one_left (Tent.weight_bound p ..).1 (hσ _)
  refine (sum_le_sum (s := univ) fun x _ => j x).trans_eq ?_
  simp only [Tent.weight,← mul_sum,Tent.peak_mass C _ w,Tent.coef]
  exact div_mul_cancel₀ _ (Tent.mass_pos p).ne'

theorem overlay_lip (y z : X) :
    |overlay G T σ y - overlay G T σ z| ≤ 54 * G.dist y z := by
  let S := ball G y T ∪ ball G z T
  let F := fun x => Tent.weight G T x y - Tent.weight G T x z
  have k : (∑ x, σ x * F x) = ∑ x ∈ S, σ x * F x := by
    refine (sum_subset (subset_univ S) fun x _ a => ?_).symm
    simp only [S,mem_union,mem_ball,not_or] at a
    unfold F
    rw [Tent.weight_off (by rw [C.symm x y]; omega),
      Tent.weight_off (by rw [C.symm x z]; omega), sub_self,mul_zero]
  have j (x) : |σ x * F x| ≤ (G.dist y z:ℝ)/T^3 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hσ _)).trans (weight_distance C p _ le_rfl)
  have f (x) : (ball G x T).card ≤ 27*T^3 := by
    refine (C.ball_card x T).trans ?_
    rw [show 27 = 3^3 by decide,← mul_pow]
    exact Nat.pow_le_pow_left (by omega) 3
  have l : (S.card : ℝ) ≤ 54*(T:ℝ)^3 := by
    exact_mod_cast (show S.card ≤ 54*T^3 from (card_union_le _ _).trans
      (by linarith only [f y,f z]))
  unfold overlay
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  change |∑ x, σ x * F x| ≤ _
  rw [k]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ (fun x _ => j x)).trans ?_)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right l (by positivity)).trans_eq (by field_simp)

omit [Fintype I] [DecidableEq I] in
theorem adjusted {f : I → ℝ} (a : D.Axial G N f) (j : 16*T ≤ N) :
    ∃ η F : X → X → ℝ, tame G 90 η ∧
      ∀ i z, f i * (overlay G T σ (D.C.edge i).x - η (D.C.edge i).x z) =
        F z (D.C.edge i).y - F z (D.C.edge i).x := by
  obtain ⟨u,g,w,b,e⟩ := a
  let φ := overlay G T σ
  refine ⟨fun x z => φ x - φ z * g x z,fun z y => φ z * u z y, ⟨?_,?_⟩,?_⟩
  · intro z
    simp [w]
  · intro x y z
    have l : |φ z| ≤ N := (overlay_abs C hσ p (by omega) z).trans
      (by exact_mod_cast (show T ≤ N by omega))
    have q := (mul_le_mul_of_nonneg_right l (abs_nonneg (g x z - g y z))).trans (b x y z)
    have o := abs_sub (φ x - φ y) (φ z * (g x z - g y z))
    rw [abs_mul] at o
    rw [show φ x - φ z*g x z - (φ y - φ z*g y z) =
      φ x - φ y - φ z*(g x z - g y z) by ring]
    apply o.trans
    unfold φ at *
    linarith only [overlay_lip C hσ p x y,q]
  intro i z
  change f i * (φ _ - (φ _ - _)) = _
  rw [sub_sub_cancel,mul_left_comm,e,mul_sub]

end

theorem test_linear (f : I → ℝ) (T : ℕ) (σ : X → ℝ) (z y : I × X) :
    D.test f (overlay G T σ) z y =
      ∑ x, σ x * D.test f (Tent.weight G T x) z y := by
  simp only [D.test_row,overlay,mul_sum,mul_left_comm]


theorem trace_linear (f : I → ℝ) (T : ℕ) (σ : X → ℝ) (H : I × X → I × X → ℝ) :
    traceWith D.bare D.p (D.test f (overlay G T σ)) H =
      ∑ x, σ x * traceWith D.bare D.p (D.test f (Tent.weight G T x)) H := by
  simp only [traceWith,row,test_linear,sum_mul,mul_assoc,Law.sum,Law.const_mul,mul_sum]
  rw [sum_comm]

variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  {t k : ℕ} {β M : ℝ} {x y : I × X}

variable {d τ T : ℕ} {f : I → ℝ}
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)

include a v b top endp line

theorem middle_sum (e : 16*T ≤ N) (i : 0 < T) (c : 2^k < N) (y : D.Axial G N f) :
    (2:ℝ)^k * (∑ x, |midTrace D h N k f (Tent.weight G T x)|) ≤
      midPrice N B j R r t τ K low 90 * bulkSize D G f d τ := by
  let u := fun x => midTrace D h N k f (Tent.weight G T x)
  let σ := fun x => if u x < 0 then (-1:ℝ) else 1
  have l (x) : |σ x| ≤ 1 := by unfold σ; split <;> norm_num
  have r₀ (x) : σ x * u x = |u x| := by
    unfold σ
    split
    · next j => rw [neg_one_mul,abs_of_neg j]
    next j => rw [one_mul,abs_of_nonneg (le_of_not_gt j)]
  obtain ⟨η,F,m,g⟩ := D.adjusted C l i y e
  have t₀ := a.middle v b top endp line c (by norm_num) m F g
  have q : midTrace D h N k f (overlay G T σ) = ∑ x, |u x| := by
    simp only [← r₀]
    simp only [u,midTrace,trace_linear,mul_sub,sum_sub_distrib]
  rw [q,abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at t₀
  exact t₀
end Layout

end Probe
end Gap

end PD3
