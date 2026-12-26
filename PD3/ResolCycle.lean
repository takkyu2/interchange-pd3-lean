module

public import PD3.ResolBatch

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
  {low K : ℝ} {h : I → Bool} {l m : List I}


open Current.Resol

variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  {t k : ℕ} {β M : ℝ} {x y : I × X}

variable {ι : Type} [Fintype ι] {U : ι → I × X → ℝ} {Z : ι → X → ℝ} {f : I → ℝ}
    {A E : ℝ} {z : I × X} {Y : Finset (I × X)}

variable (n : 0 ≤ A) (g : ∀ x, ∑ i, Z i x ^ 2 ≤ A)
  (w : ∀ i z, z ∈ D.cut → U i z = 0) (idle : ∀ i, D.Idle h (U i))

def batchSum (D : Probe I X) (s : X → X) (f : I → ℝ) (U : ι → I × X → ℝ) (Z : ι → X → ℝ) :=
  ∑ z ∈ D.unmarkedᶜ, stepCharge D f z * batchOff D s U Z z

section
open Real
variable (b : D.Sectioned G N f)
include a v n g w b

theorem batch_circle (c : Cycle D.truePerm Y) (l₀ : ∀ z ∈ Y, z ∉ D.unmarked) :
    |∑ z ∈ Y, stepCharge D f z * batchOff D s U Z z| ≤
      ∑ z ∈ Y, if z ∈ D.slit h univ then √(batchFee D s U Z G B j R r l A z.2) else 0 := by
  obtain ⟨p,j₀,y⟩ := a.batch_center v n g w b c l₀
  have e : (∑ z ∈ Y, stepCharge D f z * batchOff D s U Z z) =
      ∑ z ∈ Y, stepCharge D f z * (batchOff D s U Z z + p) := by
    simp only [mul_add,sum_add_distrib,← sum_mul,j₀,add_zero]
  rw [e]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z hz => ?_)
  by_cases w : stepCharge D f z = 0
  · rw [w,zero_mul,abs_zero]
    split <;> positivity
  have j₁ := step_in_slit v w
  rw [ite_eq_left j₁,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (step_le D b.1 z)).trans
    (le_sqrt_of_sq_le (by rw [sq_abs]; exact y z hz j₁))

theorem batch_bound :
    |batchSum D s f U Z| ≤ ∑ z ∈ D.slit h univ, √(batchFee D s U Z G B j R r l A z.2) := by
  let u z := if z ∈ D.slit h univ then √(batchFee D s U Z G B j R r l A z.2) else 0
  have t : (∑ z, u z) = ∑ z ∈ D.slit h univ, √(batchFee D s U Z G B j R r l A z.2) := by
    simp [u]
  rw [← t,batchSum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ D.unmarkedᶜ)
    (fun z _ _ => by unfold u; split <;> positivity))
  rw [opposite_loops,← internal_sum,← internal_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun Y y => ?_)
  obtain ⟨k,c⟩ := internal_iff.mp y
  exact a.batch_circle v n g w b c fun z hz => mem_compl.mp ((opposite_loops (D := D)).symm ▸ k hz)

include idle in
theorem batch_square
    (m : G.energy ∅ (batchGrid D s U Z) ≤ E * batchWork D U) :
    batchSum D s f U Z ^ 2 ≤ K^2 * batchPrice B j R r K low A E * vol X * batchWork D U := by
  let M := batchFee D s U Z G B j R r l A
  let H := D.slit h univ
  have e (x) : 0 ≤ M x := fee_pos D s U Z G B j R r l n x
  have d := sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℝ)) (fun z => √(M z.2))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_sqrt (e _)] at d
  have u := pow_le_pow_left₀ (abs_nonneg _) (a.batch_bound v n g w b) 2
  rw [sq_abs] at u
  have k := (v.slit_total M e).trans (mul_le_mul_of_nonneg_left (a.fee_total v n idle m) v.bound)
  have y := v.bound
  refine (u.trans d).trans ((mul_le_mul v.slit_volume k
    (sum_nonneg fun z _ => e z.2) (by unfold vol; positivity)).trans_eq ?_)
  ring

end

def batchJump (D : Probe I X) (f : I → ℝ) (U : ι → I × X → ℝ) (Z : ι → X → ℝ) :=
  ∑ i ∈ freeHits D, f i * jumpAt D (batchRow D U Z) i

include v n g in
theorem batch_jump (b : ∀ i, |f i| ≤ 1) :
    batchJump D f U Z ^ 2 ≤ K*(4/low)*A*vol X*batchWork D U := by
  have y : (∑ i ∈ freeHits D, f i ^ 2) ≤ K * vol X := by
    refine (sum_le_card_nsmul _ _ (1:ℝ) fun i _ => ?_).trans ?_
    · simpa using pow_le_pow_left₀ (abs_nonneg _) (b i) 2
    rw [nsmul_eq_mul,mul_one]
    exact hit_bound v
  have q (i : I) : jumpAt D (batchRow D U Z) i ^ 2 ≤ A * ∑ j, jumpAt D (U j) i ^ 2 := by
    unfold jumpAt batchRow
    simp only [← sum_sub_distrib,← mul_sub]
    exact (sum_mul_sq_le_sq_mul_sq ..).trans
      (mul_le_mul_of_nonneg_right (g _) (sum_nonneg fun _ _ => sq_nonneg _))
  have z := v.bound
  have w₁ : ∑ i ∈ freeHits D, jumpAt D (batchRow D U Z) i ^ 2 ≤ A*((4/low)*batchWork D U) := by
    apply (sum_le_sum fun i _ => q i).trans
    rw [← mul_sum,sum_comm,batchWork,mul_sum (a := 4/low)]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => jump_sum v (U j)) n
  exact (sum_mul_sq_le_sq_mul_sq (freeHits D) f (jumpAt D (batchRow D U Z))).trans
    ((mul_le_mul y w₁ (sum_nonneg fun _ _ => sq_nonneg _)
      (by unfold vol; positivity)).trans_eq (by ring))

theorem batch_identity (D : Probe I X) (s : X → X) (f : I → ℝ)
    (U : ι → I × X → ℝ) (Z : ι → X → ℝ) :
    (∑ i, ∑ z, D.source f (Z i) z * U i z) =
      batchSum D s f U Z - batchJump D f U Z -
        ∑ x, D.current f x * batchGrid D s U Z x := by
  have q (i) : jumpAt D (batchOff D s U Z) i = jumpAt D (batchRow D U Z) i := by
    simp [jumpAt,batchOff]
  have b := D.split_source f (fun _ => 1) (batchGrid D s U Z)
  simp only [D.source_eq,mul_one,one_mul] at b
  rw [batchSum,dropped_free,batchJump]
  simp only [q,add_sub_cancel_right]
  unfold batchOff
  rw [sum_comm]
  simp only [mul_sub,sum_sub_distrib,b,sub_neg_eq_add,add_sub_cancel_right]
  apply sum_congr rfl
  intro z _
  simp only [batchRow,D.source_eq,mul_assoc,mul_sum]

def marginal (B j R r t τ : ℕ) (K low A E L : ℝ) (G : Ground X) (J₀ : X → ℝ) :=
  (K^2 * batchPrice B j R r K low A E + K*(4/low)*A)*vol X +
  Tent.dualLoss τ t * E * Tent.modes G J₀ τ +
  3*L*(∑ x, J₀ x)^2

include a v n g w idle in
theorem batch_action (b : D.Sectioned G N f) {τ : ℕ} (top : Moving.Top N t)
    (endp : Tent.RangeEnd N τ) {L : ℝ}
    (m : G.energy ∅ (batchGrid D s U Z) ≤ E * batchWork D U)
    (j₀ : Moving.level C (batchGrid D s U Z) t D.x ^ 2 ≤ L * batchWork D U) :
    (∑ i, ∑ z, D.source f (Z i) z * U i z)^2 ≤
      3 * marginal B j R r t τ K low A E L G (D.current f) * batchWork D U := by
  have e := Tent.dual C (D.current f) (batchGrid D s U Z) D.x top endp
  have p := e.trans (add_le_add
    (mul_le_mul_of_nonneg_left m (mul_nonneg (Tent.dual_nonneg ..) (Tent.modes_nonneg ..)))
    (mul_le_mul_of_nonneg_left j₀ (by positivity)))
  have z (x y z : ℝ) : (x-y-z)^2 ≤ 3*(x^2+y^2+z^2) := by
    linarith only [sq_nonneg (x+y),sq_nonneg (x+z),sq_nonneg (y-z)]
  rw [batch_identity D s]
  apply (z _ _ _).trans
  unfold marginal
  linarith only [a.batch_square v n g w idle b m,batch_jump (U := U) v n g b.1,p]

end Layout
end Probe
end Gap

end PD3
