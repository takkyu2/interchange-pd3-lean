module

public import PD3.ReturnBound
public import PD3.ReadPrice
public import Toth34.Powers

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)


open Canopy Alarm
variable {G : Ground X} {N B J k n j : ℕ} {q d s t : ℝ}

omit [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X] in
theorem partial_sweeps (L : List (List I)) (l : ∀ i ∈ L, G.Sweep C.edge i)
    (o : C.order = L.flatten) (hq : 0 < q) (v : q ≤ d) (h : 2*d ≤ L.length*q) :
    ∃ W : List (List I), (∀ i ∈ W, G.Sweep C.edge i) ∧
      (∃ m, C.order = W.flatten ++ m) ∧ d ≤ W.length*q ∧ W.length*q ≤ 2*d := by
  let n := ⌈d/q⌉₊
  have a : d ≤ n*q := (div_le_iff₀ hq).mp (Nat.le_ceil _)
  have b : n*q ≤ 2*d := by
    have e := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (div_nonneg (hq.le.trans v) hq.le)).le hq.le
    rw [add_mul,one_mul,div_mul_cancel₀ _ hq.ne'] at e
    exact e.trans (by linarith)
  have c : n ≤ L.length := by exact_mod_cast le_of_mul_le_mul_right (b.trans h) hq
  refine ⟨L.take n,fun i hi => l i (List.mem_of_mem_take hi),
    ⟨(L.drop n).flatten,by rw [← List.flatten_append,List.take_append_drop,o]⟩,?_⟩
  rw [List.length_take,min_eq_left c]
  exact ⟨a,b⟩

/-- Pure numerical conditions, discharged uniformly for large fixed times. -/
def Costs (B n : ℕ) (t s d : ℝ) : Prop :=
  2 ≤ t ∧ 0 < d ∧ 4*d ≤ s ∧ 256*s ≤ (B^n:ℕ) ∧
  priceFactor B * ((B^n:ℕ):ℝ)^3 * ((1/t)^90)^6 ≤ 1/2 ∧
  localRate (B^n) (2*d) ≤ ((1/t)^1000)^(6*2^(n+1))

def price (X : Type) [Fintype X] (B n J j : ℕ) (s d t : ℝ) :=
  penalty B n j s d + failureCost X J j (t^103)

def pinNumber (B n J j : ℕ) (a : Levels) : ℝ :=
  (2*(reach B (B^n) j:ℝ)+1) + capacity a J

def boxSize (B n j : ℕ) := (4*reach B (B^n) j+1)^3

variable [Nonempty X] (Z : Chart 3 N G)

include Z in
theorem schedule_gap (g : RangeOK B N J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/t^104) (cost : Costs B P.n t s d)
    (h : B^P.n ≤ N) (le : j ≤ J) (r : 4*reach B (B^P.n) j < N)
    (edges : ∀ i, C.edge i ∈ G.edges)
    (L : List (List I)) (l : ∀ i ∈ L, G.Sweep C.edge i) (o : C.order = L.flatten)
    (u : ∀ i, (p i).mass true = q) (hq : 0 < q) (v : q ≤ 1/128) (qd : q ≤ d)
    (hs : L.length*q ≤ s) (sl : s/2 ≤ L.length*q)
    (one : (C.circuit.deck p).OnePoint P.a (Sparse G B 2))
    {a : ℕ} (m : boxSize B P.n j ≤ a) (M : ℕ) :
    let f := (C.circuit.deck p).smallFraction
    (joint p).E (f M) - (joint p).E (f a) ≤
      price X B P.n J j s d t + meshLoss G q (Fintype.card I) +
        pinNumber B P.n J j P.a * M / vol X := by
  obtain ⟨ht,hd,ds,st,pc,lc⟩ := cost
  obtain ⟨W,w,⟨e,he⟩,wl,wu⟩ := partial_sweeps C L l o hq qd (by linarith)
  let R := reach B (B^P.n) j
  let F := diagonal Z R
  let U := fun x => ball G x (2*R)
  have b : ∀ x, (U x).card ≤ a := by
    intro x
    apply (Z.ball_card x (2*R)).trans
    rw [show 2*(2*R)+1 = 4*R+1 by omega]
    exact m
  have sz := Z.enough g (by decide) room
  have cap := (mult_bounds P.a J).2.2.1
  have pos := P.a.N_pos.trans_le cap
  have hv : capacity P.a J ≤ vol X := by linarith
  have cm (T) (sT : Sparse G B 2 T) := Z.count_bound g sT (le_refl P.a.δ)
  have sz' (T) (sT : Sparse G B 2 T) : 2*Levels.count T.card P.a.δ ≤ vol X :=
    (mul_le_mul_of_nonneg_left (cm T sT) (by norm_num : (0:ℝ) ≤ 2)).trans sz
  have hp := obstacle_price C p P.a _ sz' (Z.few g (by decide) (by decide) room) one cap hv
  have hot (y : X) := (hot_price Z C p u hq.le v L W l o
    ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 256)).trans st) w wu y).trans lc
  have z (x : X) : x ∈ U x := mem_ball.mpr ((G.self x).trans_le (Nat.zero_le _))
  refine (finite_gap C p z b F pos.le hv (η := price X B P.n J j s d t +
    meshLoss G q (Fintype.card I)) ?_ M).trans (add_le_add le_rfl ?_)
  · intro x
    apply return_cost C p Z g P.ample h edges L W l o w he u hq.le (by linarith)
      hs hd wl r x t (capacity P.a J) F (U x) (by exact subset_rfl) (by exact subset_rfl)
    apply cover_estimate Z C p W.flatten x F (U x) _ g ht le (width_le_reach ..) edges hq.le pc _ hot
    intro T hT
    have pp := hp T hT (cm T hT) F (U x) x
    rw [dt] at pp
    exact pp
  have fd : (F.card:ℝ) ≤ 2*(R:ℝ)+1 := by exact_mod_cast diagonal_size Z R
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add fd le_rfl) (Nat.cast_nonneg _)) (vol_pos X).le

end Gap

end PD3
