module

public import PD3.ConductRisk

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

open Current Probe
variable {p K ε : ℝ} {h w : I → Bool} {l m : List I} {S : Schedule I X} {a : I → ℝ}
  {U : Finset X} {τ : Equiv.Perm X} {u : X → X → ℝ}
open Flags Real
variable {q : ℝ}
section
variable (C : Schedule I X)

omit [DecidableEq X] in
theorem flag_risk {d s : ℝ} (hq : 0 ≤ q) (hp : 0 < p) (b : q ≤ p)
    (L W : List (List I)) (l : ∀ i ∈ L, G.Sweep C.edge i)
    (o : C.order = L.flatten) (w : ∀ i ∈ W, G.Sweep C.edge i) (n : W.flatten.Nodup)
    (hs : L.length*q ≤ s) (hd : d ≤ W.length*q) :
    ∀ x, (Flags.marks I q p).prob (fun h => x ∈ failed G C W.flatten (32*s/p) h) ≤
      exp (-(32*s/p)/2)+8*exp (-(d/p)/2) := by
  let μ := Flags.marks I q p
  let A := fun e h => count (opportunities C W.flatten e) h = 0
  let D := fun x h => 32*s/p < (count (incident C x) h:ℝ)
  have a := div_nonneg hq hp.le
  have c := (div_le_one hp).mpr b
  have a' (e) (he : e ∈ G.edges) : μ.prob (A e) ≤ exp (-(d/p)/2) := by
    refine (no_choice a c _).trans ?_
    rw [per_edge C W w n he,neg_mul,← mul_div_assoc,exp_le_exp]
    gcongr
  have b' (x : X) : μ.prob (D x) ≤ exp (-(32*s/p)/2) := by
    apply too_many a c
    rw [← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp.le
    have t : ((incident C x).card:ℝ) ≤ L.length*8 := by exact_mod_cast per_site C L l o x
    linarith only [hs,mul_le_mul_of_nonneg_right t hq]

  intro x
  let U := G.edges.filter fun e => e.Touch x
  have a₁ : μ.prob (fun h => ∃ e ∈ G.edges, e.Touch x ∧ A e h) ≤
      8 * exp (-(d/p)/2) := by
    refine (μ.prob_le_sum U A (fun _ ⟨e,h,t,z⟩ => ⟨e,mem_filter.mpr ⟨h,t⟩,z⟩)).trans ?_
    refine (sum_le_sum (fun e m => a' e (mem_filter.mp m).1)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree x) (exp_pos _).le
  exact Fine.prob_or μ (b' x) a₁ fun _ v => (mem_filter.mp v).2

end

omit [DecidableEq X] in
theorem fire_risk (P : I → Law Bool) (u : ∀ i, (P i).mass true = q) (a : 0 ≤ q)
    (L : List (List I)) (s : ∀ l ∈ L, G.Sweep S.edge l) (x : X) :
    (joint P).prob (fun w => x ∈ fired S L.flatten w) ≤ 8 * (L.length*q) :=
  ((joint P).prob_mono (fun _ h => (mem_filter.mp h).2)).trans (Alarm.fire_bound S P u a L s x)

def flags (I : Type) [Fintype I] [DecidableEq I] (q p : ℝ) : Law ((I → Bool) × (I → Bool)) where
  mass z := (Flags.marks I q p).mass z.1 * (joint (rates p z.1)).mass z.2
  nonneg _ := mul_nonneg (Law.nonneg ..) (Law.nonneg ..)
  norm := by rw [Fintype.sum_prod_type]; simp [← mul_sum,Law.norm]

theorem flags_E (q p : ℝ) (f : (I → Bool) × (I → Bool) → ℝ) :
    (flags I q p).E f =
    (Flags.marks I q p).E fun h => (joint (rates p h)).E fun w => f (h,w) := by
  simp only [Law.E,flags,Fintype.sum_prod_type,mul_assoc,mul_sum]

def experiment (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (M q p : ℝ) :=
  (chooseSet X (M/vol X)).pair (flags I q p)

theorem marginal (hq : 0 ≤ q) (hp : 0 < p) (b : q ≤ p) (c : p ≤ 1)
    (P : I → Law Bool) (u : ∀ i, (P i).mass true = q)
    (M : ℝ) (F : SampleSpace I X → ℝ) :
    ((experiment I X M q p).E fun o => F (o.1,o.2.2)) = (rateLaw X P M).E F := by
  rw [experiment,Law.pair_E,rateLaw,Law.pair_E]
  refine Law.congr _ fun U => ?_
  rw [flags_E]
  exact Flags.combine hq b hp c P u fun w => F (U,w)

end Conduct
end Gap

end PD3
