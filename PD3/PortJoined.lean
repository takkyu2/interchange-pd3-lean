module

public import PD3.PortTariff
public import PD3.HighScatter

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

open Current Current.PeriodFlow Wind
variable {U P : Finset X} {π : Equiv.Perm X}

theorem join_estimate {r x y z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) (k : y^2 ≤ r*z) :
    (y+x)^2 ≤ (r+1)*(x^2+z) := by
  have t : 2*y*x ≤ r*x^2+z := by
    rcases hr.eq_or_lt with e|h
    · rw [← e,zero_mul] at k ⊢
      have c : y = 0 := by nlinarith
      simp [c,hz]
    apply le_of_mul_le_mul_left _ h
    nlinarith only [k,sq_nonneg (r*x-y)]
  linarith

theorem joined_sum (f : X → ℝ) (u : P ⊆ U) :
    (∑ y ∈ dead π P, f y)^2 ≤ ((U \ P).card+1:ℝ) *
      ((∑ y ∈ dead π U, f y)^2 + arcSquares π U f) := by
  have b : dead π U ⊆ dead π P :=
    (closed_dead _ _).sub_dead (Disjoint.mono_left u (dead_disjoint ..))
  let T := dead π P \ dead π U
  have l : Closed π T := (closed_dead _ _).sdiff (closed_dead _ _)
  have w (y : X) (e : y ∈ T) : Live π U y :=
    not_not.mp (mt mem_dead.mpr (mem_sdiff.mp e).2)
  have t : ∑ y ∈ T, retained π U f y = ∑ y ∈ T, f y := by
    rw [sum_congr rfl (fun y v => retained_eq f (w y v)),sum_sub_distrib,sum_add_distrib,
      l.sum,add_sub_cancel_right]
  have i : T ∩ U ⊆ U \ P := by
    intro x hx
    obtain ⟨r,t⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨t,disjoint_right.mp (dead_disjoint _ _) (mem_sdiff.mp r).1⟩
  rw [← sum_sdiff b,← t,← retained_total]
  apply join_estimate (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  exact (retained_cauchy f π (Nat.cast_le.mpr (card_le_card i))).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _))

theorem joined_measured (S : Schedule I X) (w : I → Bool) (g : I × X → I × X → ℝ)
    (u : P ⊆ U) (z : ((U \ P).card:ℝ)+1 ≤ a) :
    (∑ x ∈ dead (turn S w) P, PeriodFlow.block S w (row S.circuit.wiring g w) x)^2 ≤
      a * measured S.circuit.wiring (PeriodFlow.pins S U) g w := by
  refine (joined_sum _ u).trans ?_
  rw [← dead_sum,arcSquares,← arc_project]
  exact mul_le_mul z (add_le_add (le_add_of_nonneg_right
    (sum_nonneg (fun _ _ => sq_nonneg _))) le_rfl)
    (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) (by linarith [Nat.cast_nonneg (α := ℝ) (U \ P).card])


open Spectrum Canopy Alarm Probe Probe.Layout
section
variable {d t τ e : ℕ} {u δ low M : ℝ} {f : I → ℝ} {s q : ℝ}
variable [Nonempty X] (S : Schedule I X) (p : I → Law Bool)
include C in
theorem flat_joined
    (g : RangeOK B N J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ)
    (w : adjust (Fintype.card X) B P.n i N J d t τ e s low M)
    (edges : ∀ i, S.edge i ∈ G.edges)
    (L : List (List I)) (l : ∀ i ∈ L, G.Sweep S.edge i) (o : S.order = L.flatten)
    (rates : ∀ i, (p i).mass true = q) (hq : 0 < q) (v : q ≤ 1/128) (qd : q ≤ δ)
    (ql : q ≤ low) (hs : L.length*q ≤ s) (sl : s/2 ≤ L.length*q)
    (one : (S.circuit.deck p).OnePoint P.a (Sparse G B 2))
    (sect : ∀ D : Probe I X, D.C = S → D.Sectioned G N f)
    (A : Finset X) :
    (joint p).E (fun z => ((∑ x ∈ dead (turn S z) A, PeriodFlow.block S z (row S.circuit.wiring
      (GateCharge.spatial S.circuit f) z) x)^2) ^ (e+1)) ≤
    flatPrice (Fintype.card X) (vol X) B P i N d t τ e s δ low M u := by
  obtain ⟨U,inc,h,b⟩ := select_high C S p g P room dt cost w edges L l o rates hq v qd ql
    hs sl one sect A
  have size : ((U \ A).card:ℝ)+1 ≤ pinLimit P.a i (lengthNeeded e d) 0+1 := by
    rw [card_sdiff_of_subset inc,Nat.cast_sub (card_le_card inc)]
    unfold pinLimit at h ⊢
    push_cast
    linarith only [h]
  have nn := pin_rate P.a i (lengthNeeded e d)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (pow_nonneg nn (e+1)))
  rw [← Law.const_mul]
  refine Law.mono _ fun z => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) (joined_measured S z _ inc size) _
end


end Conduct
end Gap

end PD3
