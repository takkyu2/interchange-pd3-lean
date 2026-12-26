module

public import PD3.MarkedCover
public import PD3.GapTest

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)


open Canopy

def ceiling (B n : ℕ) (s d : ℝ) : ℝ :=
  6*(4+16*s) + 6*(Grid.budget B n*(48*(4+16*s) + 6/d))

def penalty (B n j : ℕ) (s d : ℝ) := Real.sqrt (ceiling B n s d / 2^j)

def reach (B R j : ℕ) := 10*width B R j*2^j

variable {G : Ground X} {N B J n j : ℕ} (Z : Chart 3 N G) {q d s : ℝ}

theorem width_le_reach (B R j : ℕ) : width B R j ≤ reach B R j := by
  unfold reach
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 10)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

omit [Fintype X] [DecidableEq X] in
theorem fire_mean (u : ∀ i, (p i).mass true = q) (l : List I) :
    (joint p).E (fun w => (l.map fun i => ind (w i = true)).sum) = l.length*q := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Law.add,ih,List.length_cons,Nat.cast_succ]
    rw [joint_eval p i (fun b => ind (b = true))]
    have r : (p i).E (fun b => ind (b = true)) = q := by simp [Law.E,u]
    rw [r,add_mul,one_mul,add_comm]

def meshLoss (G : Ground X) (q : ℝ) (slots : ℕ) :=
  (G.edges.card:ℝ)*q*(slots*q)

theorem point_bound (D : Probe I X) (a : D.Active)
    (g : RangeOK B N J) (b : Ample B) (h : B^n ≤ N)
    (edges : ∀ i, D.C.edge i ∈ G.edges)
    (L W : List (List I)) (l : ∀ i ∈ L, G.Sweep D.C.edge i) (o : D.C.order = L.flatten)
    (w : ∀ i ∈ W, G.Sweep D.C.edge i) {m : List I} (e : D.C.order = W.flatten ++ m)
    (u : ∀ i, (D.p i).mass true = q) (hq : 0 ≤ q) (v : q ≤ 1/2)
    (hs : L.length*q ≤ s) (hd : 0 < d) (hw : d ≤ W.length*q)
    (r : 4*reach B (B^n) j < N) (y : ball G D.x (2*reach B (B^n) j) ⊆ D.B)
    (z : diagonal Z (reach B (B^n) j) ⊆ D.A) :
    likelihood D.C D.p D.A D.B D.x D.w ≤
      penalty B n j s d + ind (D.x ∉ D.A ∧ ¬Frequent G (reach B (B^n) j)
        (width B (B^n) j) (D.bad Z B J (B^n) W.flatten)) +
        (G.edges.card:ℝ)*q*D.fires D.C.order := by
  have hp : 0 ≤ penalty B n j s d := Real.sqrt_nonneg _
  have hm := mul_nonneg (mul_nonneg (Nat.cast_nonneg G.edges.card) hq) (D.fires_nonneg D.C.order)
  change ind (D.x ∉ D.A ∧ D.z ∉ D.P) * D.h D.z ≤ _
  by_cases x : D.x ∉ D.A ∧ D.z ∉ D.P
  case neg =>
    rw [ind_false x,zero_mul]
    exact add_nonneg (add_nonneg hp (ind_mem _).1) hm
  rw [ind_true x,one_mul]
  by_cases t : (G.edges.card:ℝ)*q*D.fires D.C.order ≤ 1
  case neg =>
    exact (D.h_unit a D.z).2.trans ((not_le.mp t).le.trans
      (le_add_of_nonneg_left (add_nonneg hp (ind_mem _).1)))
  refine le_add_of_le_of_nonneg ?_ hm
  by_cases f : Frequent G (reach B (B^n) j) (width B (B^n) j) (D.bad Z B J (B^n) W.flatten)
  case neg =>
    rw [ind_true ⟨x.1,f⟩]
    exact (D.h_unit a D.z).2.trans (le_add_of_nonneg_left hp)
  refine le_add_of_le_of_nonneg ?_ (ind_mem _).1
  have bp : 0 < B := by linarith [g.base]
  have nn : 0 < B^n := pow_pos bp _
  have br : B^n ≤ width B (B^n) j :=
    (show B^n ≤ factor B*B^n by have := base_width (B := B) nn; omega).trans
      (Nat.le_mul_of_pos_right _ (pow_pos bp j))
  have c := D.control a L l o hq v u hs t
  have i := D.return_energy Z a g b h (pow_le_width nn j) br le_rfl r edges y z x.1 x.2 c f
  have k := D.static_bound a c W w e hq u v hd hw
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact i.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left k (budget_pos bp n).le) (by norm_num)))


theorem return_cost (g : RangeOK B N J) (b : Ample B) (h : B^n ≤ N)
    (edges : ∀ i, C.edge i ∈ G.edges)
    (L W : List (List I)) (l : ∀ i ∈ L, G.Sweep C.edge i) (o : C.order = L.flatten)
    (w : ∀ i ∈ W, G.Sweep C.edge i) {m : List I} (e : C.order = W.flatten ++ m)
    (u : ∀ i, (p i).mass true = q) (hq : 0 ≤ q) (v' : q ≤ 1/2)
    (hs : L.length*q ≤ s) (hd : 0 < d) (hw : d ≤ W.length*q)
    (r : 4*reach B (B^n) j < N) (x : X) (t a : ℝ)
    (F U : Finset X) (y : ball G x (2*reach B (B^n) j) ⊆ U)
    (z : diagonal Z (reach B (B^n) j) ⊆ F)
    (rate : (rateLaw X p a).prob (fun o => x ∉ F ∪ o.1 ∧
      ¬Frequent G (reach B (B^n) j) (width B (B^n) j)
        ((Probe.mk C p (F ∪ o.1) U x o.2).bad Z B J (B^n) W.flatten)) ≤
        failureCost X J j (t^103)) :
    (chooseSet X (a/vol X)).E (fun A =>
      (joint p).E (likelihood C p (F ∪ A) U x)) ≤
      penalty B n j s d + failureCost X J j (t^103) + meshLoss G q (Fintype.card I) := by
  let bad := fun A v => x ∉ F ∪ A ∧ ¬Frequent G (reach B (B^n) j) (width B (B^n) j)
        ((Probe.mk C p (F ∪ A) U x v).bad Z B J (B^n) W.flatten)
  have k (A : Finset X) : (joint p).E (likelihood C p (F ∪ A) U x) ≤
      penalty B n j s d + (joint p).prob (bad A) + meshLoss G q (Fintype.card I) := by
    have d' := (joint p).mono_on (f := likelihood C p (F ∪ A) U x)
      (g := fun v => penalty B n j s d + ind (bad A v) +
        (G.edges.card:ℝ)*q*(C.order.map fun i => ind (v i = true)).sum) (fun v hv =>
        point_bound Z (Probe.mk C p (F ∪ A) U x v) hv g b h edges L W l o w e
          u hq v' hs hd hw r y (z.trans subset_union_left))
    rw [Law.add,Law.add,Law.const,Law.const_mul,fire_mean p u,C.length] at d'
    exact d'
  refine ((chooseSet X (a/vol X)).mono k).trans ?_
  rw [Law.add,Law.add,Law.const,Law.const]
  rw [Law.prob,rateLaw,Law.pair_E] at rate
  exact add_le_add (add_le_add le_rfl rate) le_rfl

end Gap

end PD3
