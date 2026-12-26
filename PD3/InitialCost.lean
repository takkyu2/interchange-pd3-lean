module

public import PD3.MobileBound

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap

open Canopy Alarm
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  {G : Ground X} {N B J k n j R : ℕ} (Z : Chart 3 N G) {q d s t : ℝ}
  (C : Schedule I X) (p : I → Law Bool)

set_option maxHeartbeats 550000 in
theorem initial_cost (g : RangeOK B N J) (b : Ample B) (h : B^n ≤ N)
    (edges : ∀ i, C.edge i ∈ G.edges)
    (L W : List (List I)) (l : ∀ i ∈ L, G.Sweep C.edge i) (o : C.order = L.flatten)
    (w : ∀ i ∈ W, G.Sweep C.edge i) {m : List I} (e : C.order = W.flatten ++ m)
    (u : ∀ i, (p i).mass true = q) (hq : 0 ≤ q) (v' : q ≤ 1/2)
    (hs : L.length*q ≤ s) (hd : 0 < d) (hw : d ≤ W.length*q)
    (r : 4*reach B (B^n) j < N) (x : X) (err a : ℝ)
    (F : Finset X) (U : (I → Bool) → Finset X)
    (y : ∀ w, ball G x (2*reach B (B^n) j) ⊆ U w)
    {b₀ : Coord 3} (z : ray Z b₀ (reach B (B^n) j) ⊆ F)
    (rate : (rateLaw X p a).prob (fun o => x ∉ F ∪ o.1 ∧
      ¬Frequent G (reach B (B^n) j) (width B (B^n) j)
        ((Probe.mk C p (F ∪ o.1) (U o.2) x o.2).bad Z B J (B^n) W.flatten)) ≤
        err)
    {H : (I → Bool) → ℝ} (weight : ∀ w, H w ∈ Set.Icc (0:ℝ) 1) :
    (chooseSet X (a/vol X)).E (fun A =>
      (joint p).E (fun w => H w * likelihood C p (F ∪ A) (U w) x w)) ≤
      penalty B n j s d * (joint p).E H + err +
        meshLoss G q (Fintype.card I) := by
  let bad := fun A v => x ∉ F ∪ A ∧ ¬Frequent G (reach B (B^n) j) (width B (B^n) j)
    ((Probe.mk C p (F ∪ A) (U v) x v).bad Z B J (B^n) W.flatten)
  have k (A : Finset X) :
      (joint p).E (fun w => H w * likelihood C p (F ∪ A) (U w) x w) ≤
      penalty B n j s d * (joint p).E H + (joint p).prob (bad A) +
        meshLoss G q (Fintype.card I) := by
    have d' := (joint p).mono_on (f := fun v => H v * likelihood C p (F ∪ A) (U v) x v)
      (g := fun v => penalty B n j s d * H v + ind (bad A v) +
        (G.edges.card:ℝ)*q*(C.order.map fun i => ind (v i = true)).sum) (fun v hv => by
        let D := Probe.mk C p (F ∪ A) (U v) x v
        have m₀ : 0 ≤ (G.edges.card:ℝ)*q*D.fires D.C.order :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hq) (D.fires_nonneg _)
        have u₀ := mobile_bound Z D hv g b h edges L W l o w e
          u hq v' hs hd hw r (y v) (z.trans subset_union_left)
        refine (mul_le_mul_of_nonneg_left u₀ (weight v).1).trans ?_
        rw [mul_add,mul_add,mul_comm (H v) (penalty ..)]
        exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left
          (ind_mem _).1 (weight v).2)) (mul_le_of_le_one_left m₀ (weight v).2))
    rw [Law.add,Law.add,Law.const_mul,Law.const_mul,fire_mean p u,C.length] at d'
    exact d'
  refine ((chooseSet X (a/vol X)).mono k).trans ?_
  rw [Law.add,Law.add,Law.const,Law.const]
  rw [Law.prob,rateLaw,Law.pair_E] at rate
  exact add_le_add (add_le_add le_rfl rate) le_rfl

end Gap

end PD3
