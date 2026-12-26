module

public import PD3.PortFringe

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

open Alarm (separated_subset split_events sparse_part)
variable {S : Schedule I X} {F : (I → Bool) → Finset X} {q t K d s M : ℝ}
  {l m : List I} (P : I → Law Bool)
omit [Fintype X] in
theorem rate_union {A₀ A₁ A₂ : ℕ} {Ω : Type} [Fintype Ω] (μ : Law Ω) (O H : Ω → Finset X)
    (h : 2 ≤ t)
    (c : ∀ u v : ℕ, (A₂+1)*(v+u) ≤ A₀*v ∨ (A₂+1)*(v+u) ≤ A₁*u) (T : Finset X)
    (d : ∀ U ⊆ T, μ.prob (fun w => U ⊆ O w) ≤ ((1/t)^A₀)^U.card)
    (z : ∀ U ⊆ T, μ.prob (fun w => U ⊆ H w) ≤ ((1/t)^A₁)^U.card) :
    μ.prob (fun w => T ⊆ O w ∪ H w) ≤ ((1/t)^A₂)^T.card := by
  have a : 0 < t := by linarith
  let E := fun (U : Finset X) (w : Ω) => T \ U ⊆ O w ∧ U ⊆ H w
  have m (U) (b : U ∈ T.powerset) : μ.prob (E U) ≤ ((1/t)^(A₂+1))^T.card := by
    have v := mem_powerset.mp b
    have p : 0 ≤ 1/t := by positivity
    have q : 1/t ≤ 1 := (div_le_one a).mpr (by linarith)
    have e := c U.card (T \ U).card
    rw [card_sdiff_add_card_eq_card v] at e
    rw [← pow_mul]
    rcases e with k|k
    · apply ((μ.prob_mono fun _ g => g.1).trans (d _ sdiff_subset)).trans
      rw [← pow_mul]
      exact pow_le_pow_of_le_one p q k
    apply ((μ.prob_mono fun _ g => g.2).trans (z _ v)).trans
    rw [← pow_mul]
    exact pow_le_pow_of_le_one p q k
  apply le_trans _ ((sum_le_sum m).trans ?_)
  · apply μ.prob_le_sum _ E
    intro w u
    refine ⟨T ∩ H w,mem_powerset.mpr inter_subset_left,?_,inter_subset_right⟩
    intro x hx
    obtain ⟨v,k⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (u v)).resolve_right (fun g => k (mem_inter.mpr ⟨v,g⟩))
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [pow_succ (1/t) A₂,mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by
    rw [← mul_div_assoc,mul_one]
    exact (div_le_one a).mpr h)


def thinFee (s d p : ℝ) :=
  Real.exp (-(32*s/p)/2)+8*Real.exp (-(d/p)/2)

theorem fix_rate (hd : 0 < d) (ds : 4*d ≤ s) (a : ℝ) (ta : 0 < a) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1/128 ∧ thinFee s d p ≤ a := by
  let p := min (1/128) (d*a/18)
  have v : 0 < p := by unfold p; positivity
  have w : p ≤ d*a/18 := min_le_right ..
  refine ⟨p,v,min_le_left ..,?_⟩
  have h : Real.exp (-(d/p)/2) ≤ a/9 := by
    rw [neg_div,Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 9)]
    have e : 9 ≤ a*(d/p/2) := by
      field_simp
      linarith
    rw [one_mul]
    exact e.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)) ta.le)
  have h' : Real.exp (-(32*s/p)/2) ≤ Real.exp (-(d/p)/2) := by
    rw [Real.exp_le_exp]
    gcongr
    linarith
  unfold thinFee
  linarith


def sufficient (B r : ℕ) (t s d p : ℝ) :=
  size (B^r+16)*thinFee s d p ≤ ((1/t)^10000)^(6*2^(r+1))

theorem shield_rate (hd : 0 < d) (ds : 4*d ≤ s) (h : 2 ≤ t) (B r : ℕ) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1/128 ∧ sufficient B r t s d p := by
  have z : 0 < size (B^r+16) := by unfold size; positivity
  have tp : 0 < t := by linarith
  obtain ⟨p,a,b,c⟩ := fix_rate hd ds (((1/t)^10000)^(6*2^(r+1))/size (B^r+16)) (by positivity)
  exact ⟨p,a,b,(le_div_iff₀' z).mp c⟩


include C in
theorem local_union (M : ℝ) (g : 100000 ≤ B) (f : 2 ≤ t)
    (hq : 0 ≤ q) (hp : 0 < p) (b : q ≤ p) (c : p ≤ 1)
    (e : ∀ i, S.edge i ∈ G.edges) (un : ∀ i, (P i).mass true = q)
    (hw : ∀ x, (joint P).prob (fun w => x ∈ Alarm.hot G (B^r) q S l w) ≤
      ((1/t)^1000)^(6*2^(r+1)))
    (ff : ∀ x, (Flags.marks I q p).prob (fun h => x ∈ failed G S l K h) ≤ thinFee s d p)
    (z : sufficient B r t s d p) (T : Finset X) (hs : Sparse G B 2 T) :
    (experiment I X M q p).prob (fun o =>
      T ⊆ Alarm.hot G (B^r) q S l o.2.2 ∪ fringe G (B^r) (failed G S l K o.2.1)) ≤
        ((1/t)^900)^T.card := by
  have tp : 0 < t := by linarith
  have w : 1/t ≤ 1 := (div_le_one tp).mpr (by linarith)
  apply rate_union (A₀ := 1000) (A₁ := 10000) (experiment I X M q p)
    (fun o => Alarm.hot G (B^r) q S l o.2.2)
    (fun o => fringe G (B^r) (failed G S l K o.2.1)) f (by intros; omega)
  · intro U m
    rw [Law.prob,marginal hq hp b c P un M
      (fun o => ind (U ⊆ Alarm.hot G (B^r) q S l o.2)),rateLaw,Law.pair_E]
    simp only [Law.const]
    exact Alarm.hot_sparse C P g e (by positivity) (pow_le_one₀ (by positivity) w) hw
      (sparse_part hs m)
  intro U m
  simp only [Law.prob,experiment,Law.pair_E,flags_E,Law.const]
  exact fringe_sparse C (fun _ => Law.coin (q/p)) g e failed_local (by positivity)
    (pow_le_one₀ (by positivity) w) (fun x =>
      (fringe_price C (fun _ => Law.coin (q/p)) (by unfold thinFee; positivity) ff (B^r) x).trans z)
    (sparse_part hs m)


end Conduct
end Gap

end PD3
