module

public import PD3.PortDecay

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Slots Current Current.PeriodFlow MeshLift Wind
set_option synthInstance.maxSize 512
variable {s ρ : ℝ} {n m : ℕ}
def wordArcs (d : Fin 3) (P : Finset (Point 3 n)) (w : List Bond3) :=
  arcSquares (restrictBox n (Period.transact (endpoint n) w)) P
    (fun x => (wordLift n w x.val d:ℝ))

def actualArcs (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (ω : Ω) :=
  arcSquares (physical s n ω) P (fun x => (lift s n ω x.val d:ℝ))

theorem wordArcs_bound (d : Fin 3) (P : Finset (Point 3 n)) (w : List Bond3) :
    |wordArcs d P w| ≤ 2*(Fintype.card (Point 3 n):ℝ)^2 * (w.length:ℝ)^2 := by
  rw [wordArcs,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  refine le_trans ?_ (MeshLift.wordScatter_bound d P w)
  rw [MeshLift.wordScatter,abs_of_nonneg (scatter_nonneg ..),scatter]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

theorem arcs_history (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (ω : Ω) :
    wordArcs d P (history s n ω) = actualArcs s d P ω := by
  unfold wordArcs actualArcs physical
  rw [box_word]
  rfl

def trialArcs (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (m : ℕ)
    (w : Indices 3 n s m → Bool) :=
  arcSquares (turn (table n s m) w) P (PeriodFlow.block (table n s m) w
    (row (table n s m).circuit.wiring (chargeAt n s m d) w))

theorem trialArcs_eq (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (m : ℕ)
    (w : Indices 3 n s m → Bool) :
    wordArcs d P (concatenate s (approx s (bonds 3 n) m w)) = trialArcs s d P m w := by
  rw [trialArcs,block_lift,wordArcs,restriction (σ := turn (table n s m) w)
    (f := Period.transact (endpoint n) (concatenate s (approx s (bonds 3 n) m w)))
    (enact 3 n s m (by decide) w)]

theorem arcs_limit (hs : 0 < s) (d : Fin 3) (P : Finset (Point 3 n)) :
    Integrable (actualArcs s d P) (law 3 s) ∧
    Tendsto (fun m => (joint (gates n s m)).E (trialArcs s d P m)) atTop
      (𝓝 (∫ ω, actualArcs s d P ω ∂law 3 s)) := by
  have e := trial_word (n := n) hs (k := 2) (C := 2*(Fintype.card (Point 3 n):ℝ)^2)
    (by positivity) (wordArcs d P) (wordArcs_bound d P)
  simp only [arcs_history,trial,trialArcs_eq] at e
  exact e


def arcStudy (n : ℕ) (s ρ : ℝ) (m : ℕ) :=
  (rateLaw (Point 3 n) (gates n s m) (ρ*V n)).E fun o => trialArcs s 0 o.1 m o.2

theorem arc_mean (hs : 0 < s) (ρ : ℝ) (n : ℕ) :
    Pin.mean s ρ n 0 * V n =
    (chooseSet (Point 3 n) ρ).E (fun P => ∫ ω, actualArcs s 0 P ω ∂law 3 s) := by
  let μ := chooseSet (Point 3 n) ρ
  change (∫ ω, ∑ P, μ.mass P * Pin.quad s n 0 ω (P.image Subtype.val) ∂law 3 s)*V n = _
  rw [integral_finsetSum _ (fun P _ => (Pin.quad_int hs n 0 (P.image Subtype.val)).const_mul
    (μ.mass P)),sum_mul]
  refine sum_congr rfl fun P _ => ?_
  rw [integral_const_mul]
  simp_rw [Pin.fixed_quad,integral_div]
  rw [mul_assoc,div_mul_cancel₀ _ (V_pos n).ne']
  rfl

theorem study_limit (hs : 0 < s) (ρ : ℝ) (n : ℕ) :
    Tendsto (arcStudy n s ρ) atTop (𝓝 (Pin.mean s ρ n 0 * V n)) := by
  rw [arc_mean hs]
  unfold arcStudy rateLaw
  simp only [Law.pair_E,vol_eq,mul_div_cancel_right₀ _ (V_pos n).ne']
  exact tendsto_finsetSum univ fun P _ => (arcs_limit hs 0 P).2.const_mul _


theorem trial_sandwich (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (m : ℕ)
    (Q : Indices 3 n s m → Law Bool) :
    (joint Q).E (refEnergy (table n s m).circuit.wiring Q
      (face (table n s m).circuit.first P) (chargeAt n s m d)) ∈
    Set.Icc ((joint Q).E (trialArcs s d P m))
      (2*(joint Q).E (trialScatter s d P m) - (joint Q).E (trialArcs s d P m)) := by
  let S := table n s m
  let R := PeriodFlow.pins S P
  let F := chargeAt n s m d
  let c := S.circuit.wiring
  have f : Conserved c F := GateCharge.conserved _ 0 _
  have a (w) : arcSum (c.perm w) R F = trialArcs s d P m w := arc_project S w P F
  rw [← complete_identity Q R f]
  simp only [a]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) ((joint Q).nonneg_E fun w =>
      sum_nonneg fun Z _ => mul_nonneg (ind_mem _).1 (sq_nonneg _)))
  rw [le_sub_iff_add_le,← Law.const_mul,← Law.const_mul,← Law.add,← Law.add]
  refine (joint Q).mono fun w => ?_
  have t : oneCost c R (Current.accessible c Q R) (fun _ _ => F) w ≤ deadSquares c R F w :=
    sum_le_sum fun Z _ => mul_le_of_le_one_left (sq_nonneg _) (ind_mem _).2
  exact (show ∀ a b c : ℝ, b ≤ c → a+2*b+a ≤ 2*(c+a) by intros; linarith) _ _ _
    (t.trans (cycle_down S w P F))

theorem study_bounds (hs : 0 < s) (hq : 0 ≤ chance s m) (hp : 0 < p)
    (b : chance s m ≤ p) (c : p ≤ 1) (n : ℕ) (ρ : ℝ) :
    (lot n s ρ p m).E (referenceMean (table n s m) (direction 0) p) ∈
    Set.Icc (arcStudy n s ρ m) (2*sumTrials n s (ρ*V n) m - arcStudy n s ρ m) := by
  rw [sumTrials,arcStudy,← marginal hq hp b c (gates n s m) (equal_rate hs _ _)
    (ρ*V n) (fun o => trialScatter s 0 o.1 m o.2),
    ← marginal hq hp b c (gates n s m) (equal_rate hs _ _)
    (ρ*V n) (fun o => trialArcs s 0 o.1 m o.2)]
  simp only [lot,experiment,Law.pair_E,flags_E,← Law.const_mul,← Law.sub]
  exact ⟨Law.mono _ fun P => Law.mono _ fun h =>
    (trial_sandwich s 0 P m (Flags.rates p h)).1,Law.mono _ fun P => Law.mono _ fun h =>
    by rw [Law.sub,Law.const_mul]; exact (trial_sandwich s 0 P m (Flags.rates p h)).2⟩


end Conduct
end Gap

end PD3
