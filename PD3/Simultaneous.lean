module

public import PD3.Dense

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Grid Toth34.Route
open Contact Parts Real
namespace Gap
namespace Fine

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J j k r R H : ℕ} (C : Chart 3 N G) {t q m : ℝ}

open Alarm Canopy

def blocked (G : Ground X) (R : ℕ) (q : ℝ) (S : Schedule I X) (l : List I)
    (P : Finset X) (w : I → Bool) :=
  dead (turn S w) P ∪ Alarm.hot G R q S l w

def clearOf (C : Chart 3 N G) (B J R H r : ℕ) (q : ℝ) (S : Schedule I X)
    (l : List I) (P : Finset X) (w : I → Bool) (x : X) :=
  Frequent G R H (red C B J r (blocked G r q S l P w ∪ Current.inputs (turn S w) P x))

def clearAll (C : Chart 3 N G) (B J R H r : ℕ) (q : ℝ) (S : Schedule I X)
    (l : List I) (P : Finset X) (w : I → Bool) :=
  ∀ x ∈ P, clearOf C B J R H r q S l P w x

theorem access (S : Schedule I X) (p : I → Law Bool) (l : List I) (P : Finset X)
    (w : I → Bool) (x : X) :
    (Probe.mk S p P univ x w).accessible C B J R H r q l ↔
      clearOf C B J R H r q S l (insert x P) w x := by
  let D := Probe.mk S p P univ x w
  have y : expanded D G r q l =
      blocked G r q S l (insert x P) w ∪ Current.inputs (turn S w) (insert x P) x := by
    rw [expanded,D.slice_read rfl,union_right_comm]
    rfl
  unfold Probe.accessible
  rw [show expanded (Probe.mk S p P univ x w) G r q l = _ from y]
  rfl

theorem simultaneous (S : Schedule I X) (p : I → Law Bool) (l : List I)
    (g : RangeOK B N J) (a : 0 ≤ m / vol X) (b : m / vol X ≤ 1/2)
    (h : 2 ≤ t) (hj : j ≤ J) (k : width B (B^r) j ≤ R)
    (e : ∀ i, S.edge i ∈ G.edges)
    (price : priceFactor B * ((B^r:ℕ):ℝ)^3 * ((1/t)^90)^6 ≤ 1/2)
    (small' : ∀ x T, Sparse G B 2 T →
      (rateLaw X p m).prob (fun o => x ∉ ∅ ∪ o.1 ∧ T ⊆ obstacles S ∅ univ x o) ≤
        (2*(1/t^104))^(T.card-1))
    (hot' : ∀ y, (joint p).prob (fun w => y ∈ hot G (B^r) q S l w) ≤
      ((1/t)^1000)^(6*2^(r+1))) :
    (rateLaw X p m).prob (fun o =>
      ¬clearAll C B J R (width B (B^r) j) (B^r) q S l o.1 o.2) ≤
      vol X * failureCost X J j (t^103) := by
  let fail x (P : Finset X) w := ¬clearOf C B J R (width B (B^r) j) (B^r) q S l P w x
  let bad x (o : SampleSpace I X) := x ∈ o.1 ∧ fail x o.1 o.2
  have u (x : X) : (rateLaw X p m).prob (bad x) ≤ failureCost X J j (t^103) := by
    have z := red_cost C S p l x ∅ univ m g h hj k e price (small' x) hot'
    let f := fun P => (joint p).prob (fail x P)
    have v := forced a b x f (fun _ => (Law.prob_mem ..).1)
    refine le_trans ?_ z
    unfold Law.prob rateLaw
    rw [Law.pair_E,Law.pair_E]
    simp only [bad,ind_and,Law.const_mul,empty_union]
    refine v.trans ?_
    apply Law.mono
    intro P
    apply mul_le_mul_of_nonneg_left _ (ind_mem _).1
    apply Law.mono
    intro w
    have y := (access (B := B) (J := J) (R := R) (H := width B (B^r) j)
      (r := B^r) (q := q) C S p l P w x)
    unfold Probe.accessible expanded at y
    simp only [obstacles,empty_union]
    exact ind_mono (fun d => mt y.mp d)
  refine ((rateLaw X p m).prob_le_sum univ bad ?_).trans
    ((sum_le_sum fun x _ => u x).trans_eq ?_)
  · intro o f
    by_contra n
    exact f fun x h => of_not_not fun l => n ⟨x,mem_univ _,h,l⟩
  rw [sum_const,nsmul_eq_mul,card_univ]; rfl

def regular (C : Chart 3 N G) (B J R H r k : ℕ) (q m : ℝ)
    (S : Schedule I X) (l : List I) (P : Finset X) (w : I → Bool) :=
  clearAll C B J R H r q S l P w ∧ P.Nonempty ∧ (P.card:ℝ) ≤ 4*m ∧ dense (turn S w) P k

def outage (X : Type) [Fintype X] (J j k : ℕ) (m t : ℝ) :=
  vol X * failureCost X J j (t^103) +
  (exp (-m) + (exp (-(4*m)/2) + vol X * exp (-(k:ℝ)*(m/vol X))))

variable [Nonempty X]

theorem failure (S : Schedule I X) (p : I → Law Bool) (l : List I)
    (g : RangeOK B N J) (a : 0 ≤ m / vol X) (b : m / vol X ≤ 1/2)
    (h : 2 ≤ t) (hj : j ≤ J) (k : width B (B^r) j ≤ R)
    (e : ∀ i, S.edge i ∈ G.edges)
    (price : priceFactor B * ((B^r:ℕ):ℝ)^3 * ((1/t)^90)^6 ≤ 1/2)
    (small' : ∀ x T, Sparse G B 2 T →
      (rateLaw X p m).prob (fun o => x ∉ ∅ ∪ o.1 ∧ T ⊆ obstacles S ∅ univ x o) ≤
        (2*(1/t^104))^(T.card-1))
    (hot' : ∀ y, (joint p).prob (fun w => y ∈ hot G (B^r) q S l w) ≤
      ((1/t)^1000)^(6*2^(r+1))) (u : ℕ) :
    (rateLaw X p m).prob (fun o =>
      ¬regular C B J R (width B (B^r) j) (B^r) u q m S l o.1 o.2) ≤
      outage X J j u m t := by
  have v := vol_pos X
  have x₁ : vol X*(m/vol X) = m := mul_div_cancel₀ _ v.ne'
  have x₂ : m/vol X ≤ 1 := by linarith
  have no : (rateLaw X p m).prob (fun o => ¬o.1.Nonempty) ≤ exp (-m) := by
    rw [Law.prob,rateLaw,Law.pair_E]
    simp only [Law.const]
    simpa only [Law.prob,neg_mul,x₁] using empty (X := X) a x₂
  have many : (rateLaw X p m).prob (fun o => 4*m < (o.1.card:ℝ)) ≤ exp (-(4*m)/2) := by
    rw [Law.prob,rateLaw,Law.pair_E]
    simp only [Law.const]
    exact crowded (X := X) a x₂ (by rw [x₁])
  have gap : (rateLaw X p m).prob (fun o => ¬dense (turn S o.2) o.1 u) ≤
      vol X * exp (-(u:ℝ)*(m/vol X)) := by
    rw [Law.prob,rateLaw,Law.pair_E,Law.swap]
    exact ((joint p).mono (fun w => miss a x₂ (turn S w) u)).trans_eq (Law.const ..)
  unfold outage
  apply prob_or _ (simultaneous C S p l g a b h hj k e price small' hot')
    (prob_or _ no (prob_or _ many gap (P := fun o => ¬((o.1.card:ℝ) ≤ 4*m ∧ dense (turn S o.2) o.1 u))
      fun _ n => (not_and_or.mp n).imp_left lt_of_not_ge)
      (P := fun o => ¬(o.1.Nonempty ∧ (o.1.card:ℝ) ≤ 4*m ∧ dense (turn S o.2) o.1 u))
      (fun _ n => not_and_or.mp n))
  exact fun _ n => not_and_or.mp n

end Fine
end Gap

end PD3
