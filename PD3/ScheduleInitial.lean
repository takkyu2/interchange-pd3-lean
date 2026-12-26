module

public import PD3.WeightedAvoid
public import PD3.RedDepth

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
theorem schedule_initial (g : RangeOK B N J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/t^104) (cost : Costs B P.n t s d)
    (h : B^P.n ≤ N) (le : j ≤ J) (r : 4*reach B (B^P.n) j < N)
    (edges : ∀ i, C.edge i ∈ G.edges)
    (L : List (List I)) (l : ∀ i ∈ L, G.Sweep C.edge i) (o : C.order = L.flatten)
    (u : ∀ i, (p i).mass true = q) (hq : 0 < q) (v : q ≤ 1/128) (qd : q ≤ d)
    (hs : L.length*q ≤ s) (sl : s/2 ≤ L.length*q)
    (one : (C.circuit.deck p).OnePoint P.a (Sparse G B 2))
    {a M m : ℕ} (big : boxSize B P.n j ≤ a)
    (small : (M:ℝ) * boxSize B P.n j ≤ vol X/2)
    (sparse : (M:ℝ) * capacity P.a j ≤ vol X/2)
    {x : X} {H : (I → Bool) → ℝ}
    (ini : Initial C x m H) (w₀ : ∀ w, H w ∈ Set.Icc (0:ℝ) 1) :
    (joint p).E (fun w => H w * ind (a + m < (orbitIn univ (C.spatial w) x).card ∧
      (orbitIn univ (C.spatial w) x).card ≤ M)) ≤
      4 * (penalty B P.n j s d * (joint p).E H + depthCost B (B^P.n) N j (t^103) +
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
  have sz := Z.enough g (by decide) room
  have cap := (mult_bounds P.a j).2.2.1
  have pos := P.a.N_pos.trans_le cap
  have hv : capacity P.a j ≤ vol X := by
    linarith only [Wind.capacity_half Z g room le,pos]
  have cm (T) (sT : Sparse G B 2 T) := Z.count_bound g sT (le_refl P.a.δ)
  have sz' (T) (sT : Sparse G B 2 T) : 2*Levels.count T.card P.a.δ ≤ vol X :=
    (mul_le_mul_of_nonneg_left (cm T sT) (by norm_num : (0:ℝ) ≤ 2)).trans sz
  have hp := obstacle_price C p P.a _ sz' (Z.few g (by decide) (by decide) room) one cap hv
  have hot (y : X) := (hot_price Z C p u hq.le v L W l o
    ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 256)).trans st) w wu y).trans lc
  have z (x : X) : x ∈ U x := mem_ball.mpr ((G.self x).trans_le (Nat.zero_le _))
  refine weighted_avoid Z p pos.le hv (r := R) (M := M) small sparse
    (fun w => (w₀ w).1) (fun w => orbitIn univ (C.spatial w) x) (a+m) ?_
  intro y
  let F := lineAt Z R y
  have r₀ (A : Finset X) :
      (joint p).E (fun w => H w * ind (a+m < (orbitIn univ (C.spatial w) x).card ∧
        Disjoint (orbitIn univ (C.spatial w) x) (F ∪ A))) ≤
      (joint p).E (fun w => H w * likelihood C p (F ∪ A) (region C x m (U x) w) x w) := by
    refine le_trans ?_ (initial_return C p ini (fun w => (w₀ w).1) (F ∪ A) (U x) (z x))
    exact Law.mono _ fun w => mul_le_mul_of_nonneg_left
      (ind_mono fun ⟨e,d⟩ => ⟨(Nat.add_le_add_right (b x) m).trans_lt e,d⟩) (w₀ w).1
  refine ((chooseSet X _).mono r₀).trans ?_
  refine initial_cost Z C p g P.ample h edges L W l o w he u hq.le (by linarith)
    hs hd wl r x (depthCost B (B^P.n) N j (t^103)) (capacity P.a j) F (region C x m (U x)) (fun _ => subset_union_left)
    (b₀ := Z.root y) (by exact subset_rfl) ?_ w₀
  refine (flexible_cover Z C p g edges x F W.flatten hq.le _ _).trans ?_
  apply red_depth Z C p W.flatten x F univ _ g ht le (width_le_reach ..) edges pc _ hot
  intro T hT wT
  have pp := hp T hT (Wind.test_capacity P.a wT) F univ x
  rw [dt] at pp
  exact pp

end Gap

end PD3
