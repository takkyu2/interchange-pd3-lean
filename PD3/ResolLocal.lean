module

public import PD3.ResolTests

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

include v

theorem family_scaled (b : ∀ i, |f i| ≤ 1)
    (n : 0 ≤ A) (g : ∀ x, ∑ i, Z i x ^ 2 ≤ A) :
    ∑ i, D.testCost f (Z i) ≤ 8*K*vol X*A + 4*D.familyWork f Z := by
  have q : ∑ i, D.freeCost f (Z i) ≤ K * vol X * A := by
    refine (sum_le_sum (s := univ) fun i _ => v.free_unit f b (Z i)).trans ?_
    rw [sum_comm]
    exact (sum_le_card_nsmul _ _ _ (fun i _ => g (D.C.edge i).x)).trans
      (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right v.candidates n)
  have r₀ : ∑ i, ∑ z, D.source f (Z i) z ^ 2 ≤ K * vol X * A := by
    have e : (∑ i, ∑ z, D.source f (Z i) z ^ 2) =
        ∑ i, ∑ z ∈ D.slit h univ, D.source f (Z i) z ^ 2 := by
      exact sum_congr rfl fun i _ => (sum_subset (subset_univ _) fun z _ w => by
        rw [v.vanishing_source f _ w]; norm_num).symm
    rw [e,sum_comm]
    refine (sum_le_card_nsmul _ _ A ?_).trans ?_
    · exact fun z _ => (sum_le_sum fun i _ => D.source_le f (Z i) b z).trans (g _)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right v.slit_volume n
  refine (sum_le_sum (s := univ) fun i _ => v.test_energy f (Z i)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  unfold familyWork
  linarith only [q,r₀]

theorem family_response (f : I → ℝ) (Z : ι → X → ℝ) :
    D.familyWork f Z =
      2 * ∑ i, ∑ z, D.source f (Z i) z * D.response f (Z i) z := by
  rw [familyWork,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold bareWork response driven source
  rw [potential_work (D.bare_grounded v.active)]
  simp only [drift,row,Current.charge,Law.const]
  exact congrArg (2*·) (sum_congr rfl fun _ _ => mul_comm ..)

include a

theorem family_thin (b : D.Sectioned G N f) {τ : ℕ} (top : Moving.Top N t)
    (endp : Tent.RangeEnd N τ) (n : 0 ≤ A) (g : ∀ x, ∑ i, Z i x ^ 2 ≤ A)
    {L : ℝ} (p : 0 ≤ E) (d₀ : 0 ≤ L)
    (m : G.energy ∅ (D.coupling f Z s) ≤ E * D.familyWork f Z)
    (m' : Moving.level C (D.coupling f Z s) t D.x ^ 2 ≤ L * D.familyWork f Z) :
    ∑ i, D.testCost f (Z i) ≤ 8*K*vol X*A +
      48*marginal B j R r t τ K low A E L G (D.current f) := by
  apply (family_scaled v b.1 n g).trans
  refine add_le_add le_rfl ?_
  have j₀ := v.bound
  have j₁ := v.positive
  have y := D.family_nonneg f Z
  rcases y.eq_or_lt with q|q
  · rw [← q,mul_zero]
    have d := Tent.dual_nonneg τ t
    have z := Tent.modes_nonneg (D.current f) G τ
    have i := localLoss_nonneg B j (2*r) R
    obtain ⟨h₁,h₂,_⟩ := losses B j R r t v.bound v.positive
    unfold marginal batchPrice vol
    positivity
  apply le_of_mul_le_mul_right _ q
  have k := a.batch_action v n g
    (U := fun i => D.response f (Z i)) (fun _ => v.driven_zero _) (fun _ => v.driven_idle _)
    b top endp (E := E) (L := L) m m'
  change _ ≤ _ * D.familyWork f Z at k
  rw [family_response v f Z] at k ⊢
  linarith only [k]

variable {d τ T : ℕ} {f : I → ℝ}
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)

include b top endp line in
theorem thin_local (e : 16*T ≤ N) (g : d ≤ T) (p : d^2 ≤ N) :
    ∑ x, D.testCost f (Tent.weight G T x) ≤ 8*K*vol X*(1/d) +
      48*marginal B j R r t τ K low (1/d) (2*productLoss B j R r t K low/d)
        (128*squareLoss B j R r t K low/d^2) G (D.current f) := by
  let U := fun x => D.response f (Tent.weight G T x)
  have k : ∀ x, D.Idle h (U x) := fun _ => v.driven_idle _
  have u : ∀ x z, z ∈ D.cut → U x z = 0 := fun _ => v.driven_zero _
  have l₀ := a.span_pos line
  have c := l₀.trans_le g
  have w : 2*(T-1)<N := by omega
  obtain ⟨l₁,l₂⟩ := bundle_nonneg B j R r t v.bound v.positive
  have i := one_div_le_one_div_of_le (show (0:ℝ) < d by positivity)
    (show (d:ℝ) ≤ T by exact_mod_cast g)
  refine a.family_thin v b top endp (by positivity)
    (fun x => (Tent.columns C c w x).trans i) (by positivity) (by positivity) ?_ ?_
  · apply (a.energy_collected v U top k u line c (by omega) w).trans
    refine mul_le_mul_of_nonneg_right ?_ (work_pos ..)
    simp only [div_eq_mul_inv] at *
    linarith only [mul_le_mul_of_nonneg_left i l₂]
  apply (a.mean_collected v U top k u line c (by omega) w D.x).trans
  refine mul_le_mul_of_nonneg_right ?_ (work_pos ..)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast p)


def thinPrice (B j R r t τ : ℕ) (K low : ℝ) :=
  magnitude (8*K + 48*(K^2 * batchPrice B j R r K low 1 (2*productLoss B j R r t K low) +
      K*(4/low)))
    (96*Tent.dualLoss τ t * productLoss B j R r t K low)
    (18432*squareLoss B j R r t K low)

include b top endp line in
theorem thin_gain (e : 16*T ≤ N) (g : d ≤ T) (p : d^2 ≤ N) :
    (d:ℝ) * (∑ x, D.testCost f (Tent.weight G T x)) ≤
      thinPrice B j R r t τ K low * bulkSize D G f d τ := by
  have c : 0 < (d:ℝ) := by exact_mod_cast a.span_pos line
  refine (mul_le_mul_of_nonneg_left (a.thin_local v b top endp line e g p) c.le).trans ?_
  rw [thinPrice,bulkSize]
  apply le_trans _ (triple_bound (by unfold vol; positivity) (Tent.modes_nonneg ..)
    (by positivity) _ _ _)
  apply le_of_eq
  unfold marginal batchPrice
  field_simp
  ring

end Layout
end Probe
end Gap

end PD3
