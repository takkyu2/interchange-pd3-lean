module

public import PD3.CrossAvoid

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

variable [Nonempty X]

set_option maxHeartbeats 700000 in
include Z in
theorem schedule_cross (g : RangeOK B N J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/t^104) (cost : Costs B P.n t s d)
    (h : B^P.n ≤ N) (le : j ≤ J) (r : 4*reach B (B^P.n) j < N)
    (edges : ∀ i, C.edge i ∈ G.edges)
    (L : List (List I)) (l : ∀ i ∈ L, G.Sweep C.edge i) (o : C.order = L.flatten)
    (u : ∀ i, (p i).mass true = q) (hq : 0 < q) (v : q ≤ 1/128) (qd : q ≤ d)
    (hs : L.length*q ≤ s) (sl : s/2 ≤ L.length*q)
    (one : (C.circuit.deck p).OnePoint P.a (Sparse G B 2))
    {a M m m' : ℕ} (pm : 0 < m) (pm' : 0 < m') (big : boxSize B P.n j ≤ a)
    (small : (M:ℝ) * boxSize B P.n j ≤ vol X/2)
    (sparse : (M:ℝ) * capacity P.a j ≤ vol X/2)
    {src x : X} (ne : src ≠ x) {H : (I → Bool) → ℝ}
    (ini : TwoInitial C src x m m' H) (w₀ : ∀ w, H w ∈ Set.Icc (0:ℝ) 1) :
    (joint p).E (fun w => H w * ind (linked src x a m m' M (C.spatial w))) ≤
      4 * (penalty B P.n j s d * (joint p).E H + depthCost B (B^P.n) N j ((t^104)^4) +
        meshLoss G q (Fintype.card I)) := by
  obtain ⟨ht,hd,ds,st,pc,lc⟩ := cost
  obtain ⟨W,w,⟨e,he⟩,wl,wu⟩ := partial_sweeps C L l o hq qd (by linarith)
  let R := reach B (B^P.n) j
  let U := fun x => ball G x (2*R)
  have b : ∀ x, (U x).card ≤ a := by
    intro x
    apply (Z.ball_card x (2*R)).trans
    rw [show 2*(2*R)+1 = 4*R+1 by omega]
    exact big
  have hot (y : X) := (hot_price Z C p u hq.le v L W l o
    ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 256)).trans st) w wu y).trans lc
  simp_rw [← crossing_size]
  have hv := (mult_bounds P.a j).2.2.1
  have pos := P.a.N_pos.trans_le hv
  have hv' : capacity P.a j ≤ vol X := by
    linarith only [Wind.capacity_half Z g room le,pos]
  refine weighted_avoid Z p pos.le hv' (r := R) (M := M) small sparse
    (fun w => (w₀ w).1) (fun w => crossingSites src x a m m' M (C.spatial w)) 0 ?_
  intro y
  let F := lineAt Z R y
  refine ((chooseSet X _).mono (fun A => pair_avoid C p pm pm' (b x) ini
    (fun w => (w₀ w).1) (F ∪ A) M)).trans ?_
  refine cross_cost Z C p g P.ample h edges L W l o w he u hq.le (by linarith)
    hs hd wl r src x ne (depthCost B (B^P.n) N j ((t^104)^4)) (capacity P.a j)
    F (region C src m (U x)) (fun _ => subset_union_left)
    (b₀ := Z.root y) (by exact subset_rfl) ?_ w₀
  refine (pair_hazard Z C p g edges src x F W.flatten hq.le _ _).trans ?_
  exact Wind.survey_depth Z C p (insert src F) x (pairMarks C src x) W.flatten
    (pair_count C p F src x) g P.a room ht le dt edges one pc hot

end Gap

end PD3
