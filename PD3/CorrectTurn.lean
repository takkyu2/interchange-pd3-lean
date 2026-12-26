module

public import PD3.CorrectCost

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers

open Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) (a : I → ℝ) {G : Ground X} {l m : List I} {K p : ℝ} {h : I → Bool}
theorem calm_correct_delta {m : List I} (o : D.C.order = l ++ m)
    {x : X} (b : D.calm l x) {k : ℕ} (d : k ≤ l.length) :
    |D.compensator a (D.C₀.next^[k] D.i₀,x) - D.potentialAt (D.compensator a) x| ≤ D.siteLength a x := by
  let g := fun j => D.compensator a (D.C₀.next^[j] D.i₀,x)
  have q : k ≤ Fintype.card I := by rw [← D.C.length,o,List.length_append]; omega
  have e (j : ℕ) (hj : j < k) :
      g (j+1) - g j = D.correctedStep a (D.C₀.next^[j] D.i₀,x) := by
    have y := D.calm_true o b (show j+1 ≤ l.length by omega)
    rw [iterate_succ_apply',D.calm_true o b (show j ≤ l.length by omega)] at y
    simp only [g,correctedStep,y,corrected,correct,bias,mask,GateCharge.spatial,
      GateCharge.weight,GateCharge.signed,ite_true,Pi.zero_apply,neg_zero,ite_self,zero_add]
  change |g k - g 0| ≤ _
  rw [← sum_range_sub g,siteLength,← D.clock_sum (fun i => |D.correctedStep a (i,x)|)]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono q)
    (fun _ _ _ => abs_nonneg _))
  exact le_of_eq (sum_congr rfl fun j hj => congrArg abs (e _ (mem_range.mp hj)))

theorem calm_correct_pair {m : List I} (o : D.C.order = l ++ m) {i : I} (g : i ∈ l)
    {x : X} (b : D.calm l x) :
    |D.compensator a (i,x) - D.potentialAt (D.compensator a) x| ≤ D.siteLength a x ∧
    |D.compensator a (D.C₀.next i,x) - D.potentialAt (D.compensator a) x| ≤ D.siteLength a x := by
  obtain ⟨j,hj,rfl⟩ : ∃ j < l.length, D.C₀.next^[j] D.i₀ = i := by
    rw [D.prefix_trace o] at g
    simpa [trace] using g
  exact ⟨D.calm_correct_delta a o b hj.le,by rw [← iterate_succ_apply' D.C₀.next j]; exact D.calm_correct_delta a o b hj⟩


theorem corrected_cross (e : D.p = Flags.rates p h) (r : 0 < p) (z : p ≤ 1/2)
    (o : D.C.order = l ++ m) {i : I} (b : i ∈ l)
    (c : (D.C₀.edge i).x ∉ D.holes l) (d : (D.C₀.edge i).y ∉ D.holes l)
    (f : h i = true) :
    (a i + D.compensator a (D.C₀.next i,(D.C₀.edge i).y) -
      D.compensator a (i,(D.C₀.edge i).x))^2 ≤
      (1/p) * D.siteEnergy a (D.C₀.edge i).x := by
  have u := D.unlocked o b c d
  have w := D.correct_lower a i (D.C₀.edge i).x (fun _ => true)
  have q : (i,(D.C₀.edge i).x) ∉ D.unmarked := by
    obtain ⟨j,t,g⟩ : ∃ j < l.length, D.C₀.next^[j] D.i₀ = i := by
      rw [D.prefix_trace o] at b
      simpa [trace] using b
    have y := D.calm_true o (D.hole_free c).2 t.le
    rw [g] at y
    rw [← y,D.same_dead]
    exact (D.hole_free c).1
  have k : (D.bare).perm (fun _ => true) (i,(D.C₀.edge i).x) =
      (D.C₀.next i,(D.C₀.edge i).y) := by
    change D.C₀.perm (blend D.locked D.w (fun _ => true)) (i,(D.C₀.edge i).x) =
      (D.C₀.next i,(D.C₀.edge i).y)
    simp [Circuit.action,blend,u]
  have m : p ≤ (D.p i).mass true := by rw [e]; exact Flags.both r z f _
  rw [k,corrected,correct,bias,mask,ite_eq_right q] at w
  have y : GateCharge.spatial D.C₀ a (i,(D.C₀.edge i).x)
      (D.C₀.next i,(D.C₀.edge i).y) = a i := by
    simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed,(D.C₀.edge i).ne]
  rw [y] at w
  rw [one_div,inv_mul_eq_div,le_div_iff₀' r]
  exact (mul_le_mul_of_nonneg_right m (sq_nonneg _)).trans
    (w.trans (single_le_sum (f := fun j => D.correctCost a (j,(D.C₀.edge i).x))
      (fun j _ => D.correct_nonneg a _) (mem_univ _)))


def correctedHeight (F : X → ℝ) (x : X) := F x + D.potentialAt (D.compensator a) x

theorem tight_edge (v : D.Active) (e : D.p = Flags.rates p h) (r : 0 < p)
    (z : p ≤ 1/2) (o : D.C.order = l ++ m) {i : I} (b : i ∈ l)
    (c : (D.C₀.edge i).x ∉ D.holes l) (d : (D.C₀.edge i).y ∉ D.holes l)
    (f : h i = true) (F : X → ℝ) (t : F (D.C₀.edge i).y - F (D.C₀.edge i).x = a i)
    (cx : (Flags.count (Flags.incident D.C (D.C₀.edge i).x) h : ℝ) ≤ K)
    (cy : (Flags.count (Flags.incident D.C (D.C₀.edge i).y) h : ℝ) ≤ K) :
    (D.correctedHeight a F (D.C₀.edge i).x - D.correctedHeight a F (D.C₀.edge i).y)^2 ≤
      wireLoss K p * (D.siteEnergy a (D.C₀.edge i).x + D.siteEnergy a (D.C₀.edge i).y) := by
  have ax := (pow_le_pow_left₀ (abs_nonneg _)
    (D.calm_correct_pair a o b (D.hole_free c).2).1 2).trans
    (D.corrected_length a v e r z _ cx)
  have ay := (pow_le_pow_left₀ (abs_nonneg _)
    (D.calm_correct_pair a o b (D.hole_free d).2).2 2).trans
    (D.corrected_length a v e r z _ cy)
  rw [sq_abs] at ax ay
  have u := D.corrected_cross a e r z o b c d f
  rw [← t] at u
  let x := (D.C₀.edge i).x
  let y := (D.C₀.edge i).y
  have q := three_sq (D.correctedHeight a F x) (D.correctedHeight a F y)
    (F x + D.compensator a (i,x)) (F y + D.compensator a (D.C₀.next i,y))
  have g := mul_nonneg (by positivity : 0 ≤ 1/p) (D.site_nonneg a y)
  unfold x y at q g
  unfold correctedHeight at q ⊢
  unfold wireLoss
  linarith only [q,g,u,ax,ay]


end Probe
end Gap

end PD3
