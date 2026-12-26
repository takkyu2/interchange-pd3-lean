module

public import PD3.DriftGrid
public import PD3.GateCharge

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) (a : I → ℝ) {G : Ground X} {l m : List I} {K p : ℝ} {h : I → Bool}

def bias := mask D.unmarked (GateCharge.spatial D.C₀ a)
def compensator := potential D.bare D.p D.cut (D.bias a)
def corrected := correct (D.bias a) (D.compensator a)
def correctCost (z : I × X) :=
  (joint D.p).E fun v => D.corrected a z (D.bare.perm v z) ^ 2
def siteEnergy (x : X) := ∑ i, D.correctCost a (i,x)
def correctedStep (z : I × X) := D.corrected a z (D.truePerm z)
def siteLength (x : X) := ∑ i, |D.correctedStep a (i,x)|

theorem correct_nonneg (z) : 0 ≤ D.correctCost a z :=
  (joint D.p).nonneg_E fun _ => sq_nonneg _

theorem site_nonneg (x) : 0 ≤ D.siteEnergy a x :=
  sum_nonneg fun _ _ => D.correct_nonneg a _

theorem site_sum :
    (∑ x, D.siteEnergy a x) =
      refEnergy D.C₀.wiring D.p D.P (GateCharge.spatial D.C₀ a) D.w := by
  unfold refEnergy remaining Current.energy freshEnergy siteEnergy
  rw [sum_comm,Fintype.sum_prod_type]
  rfl

theorem correct_lower (i : I) (x : X) (v : I → Bool) :
    (D.p i).mass (v i) * D.corrected a (i,x) (D.bare.perm v (i,x)) ^ 2 ≤
      D.correctCost a (i,x) := by
  let f := fun b : Bool => D.corrected a (i,x) (D.bare.perm (fun _ => b) (i,x)) ^ 2
  have e (w : I → Bool) : D.corrected a (i,x) (D.bare.perm w (i,x)) ^ 2 = f (w i) := by
    have y : (D.bare).perm w (i,x) = (D.bare).perm (fun _ => w i) (i,x) := by
      change D.C₀.perm (blend (D.locked) D.w w) (i,x) =
        D.C₀.perm (blend (D.locked) D.w (fun _ => w i)) (i,x)
      simp [Circuit.action,blend]
    rw [y]
  rw [correctCost,e]
  simp_rw [e]
  rw [joint_eval D.p i f]
  exact single_le_sum (f := fun b => (D.p i).mass b*f b)
    (fun b _ => mul_nonneg ((D.p i).nonneg _) (sq_nonneg _)) (mem_univ _)



theorem step_lower (v : D.Active) (e : D.p = Flags.rates p h)
    (r : 0 < p) (s : p ≤ 1/2) (z : I × X) :
    p * (D.correctedStep a z)^2 ≤ D.correctCost a z := by
  obtain ⟨i,x⟩ := z
  have q := D.correct_lower a i x D.w
  rw [D.bare_self] at q
  have t : p ≤ (D.p i).mass (D.w i) := by
    rw [e]
    exact Flags.actual r s (by rw [← e]; exact v) i
  exact (mul_le_mul_of_nonneg_right t (sq_nonneg _)).trans q

theorem dead_correct (v : D.Active) {z : I × X} (t : z ∈ D.unmarked) :
    D.correctedStep a z = 0 := by
  have y := (dead_closed D.truePerm D.P z).mpr t
  have e := potential_zero (D.bare_grounded v) (D.bias a)
  rw [correctedStep,corrected,correct,compensator,e _ (mem_union_right _ y),
    e _ (mem_union_right _ t),bias,mask,ite_eq_left t]
  ring


theorem idle_correct (v : D.Active) (e : D.p = Flags.rates p h)
    (i : I) (x : X) (b : i ≠ D.i₀) (d : ¬((D.C.edge i).Touch x ∧ h i = true)) :
    D.correctedStep a (i,x) = 0 := by
  by_cases k : (i,x) ∈ D.unmarked
  · exact D.dead_correct a v k
  have y : (i,x) ∉ D.cut := fun q => (mem_union.mp q).elim
    (fun z => b ((in_face ..).mp z).1) k
  have t (v' : I → Bool) (p' : 0 < (joint D.p).mass v') :
      (D.bare).perm v' (i,x) = D.truePerm (i,x) := by
    change D.C₀.perm (blend (D.locked) D.w v') (i,x) = D.C₀.perm D.w (i,x)
    by_cases z : (D.C.edge i).Touch x
    · have j : h i ≠ true := fun r => d ⟨z,r⟩
      have l : v' i ≠ true := fun r => j (Flags.status (p := p) (by rwa [← e] : 0 <
        (joint (Flags.rates p h)).mass v') r)
      have m : D.w i ≠ true := fun r => j (Flags.status (p := p) (by rw [← e]; exact v : 0 <
        (joint (Flags.rates p h)).mass D.w) r)
      simp [Circuit.action,blend,Bool.eq_false_iff.mpr l,Bool.eq_false_iff.mpr m]
    rw [D.C₀.fixed _ _ _ z,D.C₀.fixed _ _ _ z]
  have g := centered (D.bare_grounded v) (D.bias a) (i,x) y
  have u : (joint D.p).E (fun w => row D.bare (D.corrected a) w (i,x)) =
      (joint D.p).E (fun _ => D.correctedStep a (i,x)) :=
    (joint D.p).congr_on fun w l => congrArg _ (t w l)
  rw [Law.const] at u
  exact u.symm.trans g



theorem corrected_length (v : D.Active) (e : D.p = Flags.rates p h)
    (z : 0 < p) (s : p ≤ 1/2) (x : X)
    (iCount : (Flags.count (Flags.incident D.C x) h : ℝ) ≤ K) :
    (D.siteLength a x)^2 ≤ (2+K)/p*D.siteEnergy a x := by
  let T := (Flags.incident D.C x).filter (fun i => h i = true)
  let U := insert D.i₀ T
  have t : (U.card:ℝ) ≤ 2+K := by
    have g : (U.card:ℝ) ≤ T.card+1 := by
      exact_mod_cast card_insert_le D.i₀ T
    have p : (T.card:ℝ) ≤ K := iCount
    linarith
  have m : D.siteLength a x = ∑ i ∈ U, |D.correctedStep a (i,x)| := by
    apply (sum_subset (subset_univ U) ?_).symm
    intro i _ hi
    have d : i ≠ D.i₀ := fun r => hi (mem_insert.mpr (.inl r))
    have f : ¬((D.C.edge i).Touch x ∧ h i = true) := fun r =>
      hi (mem_insert.mpr (.inr (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,r.1⟩,r.2⟩)))
    rw [D.idle_correct a v e i x d f,abs_zero]
  rw [m]
  have g := weighted_cauchy U (fun _ => 1/p) (fun i => D.correctCost a (i,x))
    (fun i => |D.correctedStep a (i,x)|) (fun _ => by positivity)
    (fun i => D.correct_nonneg a (i,x)) (by
      intro i _
      rw [sq_abs,one_div,inv_mul_eq_div]
      apply (le_div_iff₀' z).mpr
      exact D.step_lower a v e z s (i,x))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at g
  exact g.trans (mul_le_mul (div_le_div_of_nonneg_right t z.le)
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => D.correct_nonneg a _))
    (sum_nonneg fun _ _ => D.correct_nonneg a _)
    (div_nonneg ((Nat.cast_nonneg _).trans t) z.le))

end Probe
end Gap

end PD3
