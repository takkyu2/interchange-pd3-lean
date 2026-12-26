module

public import PD3.ModeDual
public import PD3.PortOverlap
public import PD3.TrackCost

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Tent
open Conduct Moving
variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N J j i h t k r R : ℕ} (C : Chart 3 N G)
  {f F U : X → ℝ} {E : Bond X → ℝ} {A a b : ℝ}

/-- A site-dependent cost may occur at either end of a bond. -/
def weightedEnergy (G : Ground X) (f U : X → ℝ) (E : Bond X → ℝ) (A : ℝ)
    (k : ℕ) :=
  ∀ (i : ℕ) (e : Bond X), e ∈ G.edges →
    e.cost ∅ f ≤ (A*(i+1:ℝ)^k + (U e.x + U e.y) / ((2^i:ℕ):ℝ)^8)*E e

def nearSquare (G : Ground X) (U : X → ℝ) (r : ℕ) (x : X) :=
  ∑ y ∈ ball G x (65*r), U y ^ 2

def weightAt (G : Ground X) (U : X → ℝ) (A : ℝ) (k i : ℕ) (x : X) :=
  A*(i+1:ℝ)^k + 2*Real.sqrt (nearSquare G U (2^i) x) / ((2^i:ℕ):ℝ)^8

omit [DecidableEq X] in
theorem near_nonneg (G : Ground X) (U : X → ℝ) (r : ℕ) (x : X) :
    0 ≤ nearSquare G U r x := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq X] in
theorem weightAt_nn (p : 0 ≤ A) (G : Ground X) (U : X → ℝ) (k i : ℕ) (x : X) :
    0 ≤ weightAt G U A k i x := by unfold weightAt; positivity

omit [DecidableEq X] in
theorem near_le (U : X → ℝ) {x y : X} (z : G.dist x y ≤ 65*r) :
    U y ≤ Real.sqrt (nearSquare G U r x) := by
  apply (le_abs_self _).trans
  exact Real.abs_le_sqrt (single_le_sum (s := ball G x (65*r))
    (f := fun z => U z ^ 2) (fun _ _ => sq_nonneg _) (mem_ball.mpr z))

theorem local_price (h : weightedEnergy G f U E A k) (u : ∀ e ∈ G.edges, 0 ≤ E e)
    (x : X) (i : ℕ) (e : Bond X) (v : e ∈ G.edges) (d : G.dist x e.x ≤ 64*2^i) :
    e.cost ∅ f ≤ weightAt G U A k i x * E e := by
  have l := (G.step x e v).2
  have y : 0 < (2:ℕ)^i := by positivity
  have a := near_le U (r := 2^i) (show G.dist x e.x ≤ 65*2^i by omega)
  have b := near_le U (r := 2^i) (show G.dist x e.y ≤ 65*2^i by omega)
  apply (h i e v).trans
  apply mul_le_mul_of_nonneg_right _ (u e v)
  unfold weightAt
  rw [two_mul]
  gcongr

theorem charge_price (h : weightedEnergy G f U E A k) (u : ∀ e ∈ G.edges, 0 ≤ E e)
    (x : X) (w : R ≤ 64*2^i) :
    Grid.charge G ∅ f x R ≤ weightAt G U A k i x * boxSum G E x R := by
  have z := charge_bound (G := G) (O := ∅) (f := f) (x := x) (r := R)
    (E := fun e => weightAt G U A k i x * E e)
    (fun e v l => local_price h u x i e v (l.trans w))
  refine z.trans_eq ?_
  unfold boxSum
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..


def localBand (G : Ground X) (F U : X → ℝ) (A : ℝ) (k i : ℕ) :=
  ((2^i:ℕ):ℝ)^2 * ∑ x, weightAt G U A k i x * convolve G F (2^i) x ^ 2

omit [DecidableEq X] in
theorem localBand_nn (p : 0 ≤ A) (G : Ground X) (F U : X → ℝ) (k i : ℕ) :
    0 ≤ localBand G F U A k i :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ =>
    mul_nonneg (weightAt_nn p _ _ _ _ _) (sq_nonneg _))

include C in
theorem local_weighted (h : weightedEnergy G f U E A k) (u : ∀ e ∈ G.edges, 0 ≤ E e)
    (v : 0 < r) (m : 2*(2*r-1) < N) (z : r ≤ 2^i) (x : X) :
    (convolve G f r x - convolve G f (2*r) x)^2 ≤
      weightAt G U A k i x * (576/(r:ℝ)*boxSum G E x (4*r)) := by
  have a := local_step C f x v m
  have w := charge_price h u x (i := i) (R := 4*r) (by omega)
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ) by positivity)
  refine a.trans ((mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 576)).trans_eq ?_)
  field_simp

include C in
omit [DecidableEq X] in
theorem box_energy (u : ∀ e ∈ G.edges, 0 ≤ E e) (v : 0 < r) (z : r ≤ 2^i) :
    (∑ x, 576/(r:ℝ)*boxSum G E x (4*r)) ≤
      ((2^i:ℕ):ℝ)^2 * (419904*∑ e ∈ G.edges, E e) := by
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (box_total C u (4*r)) (by positivity :
    0 ≤ 576/(r:ℝ))).trans ?_
  have w : size (4*r) ≤ (9*(r:ℝ))^3 := by
    unfold size
    exact_mod_cast Nat.pow_le_pow_left (by omega : 2*(4*r)+1 ≤ 9*r) 3
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg u)
  have b : 576/(r:ℝ)*(9*(r:ℝ))^3 = (r:ℝ)^2*419904 := by field_simp; ring
  exact (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 576/(r:ℝ))).trans
    (b.trans_le (by gcongr))



include C in
theorem pair_half (h : weightedEnergy G f U E A k) (u : ∀ e ∈ G.edges, 0 ≤ E e)
    (p : 0 ≤ A) (v : 0 < r) (m : 2*(2*r-1) < N) (z : r ≤ 2^i) (F : X → ℝ) :
    (∑ x, convolve G F (2^i) x * (convolve G f r x - convolve G f (2*r) x))^2 ≤
      localBand G F U A k i * (419904*∑ e ∈ G.edges, E e) := by
  let l := convolve G F (2^i)
  let a := fun x => weightAt G U A k i x * (l x)^2
  let b := fun x => 576/(r:ℝ)*boxSum G E x (4*r)
  have pa (x : X) : 0 ≤ a x := mul_nonneg (weightAt_nn p _ _ _ _ _) (sq_nonneg _)
  have pb (x : X) : 0 ≤ b x := mul_nonneg (by positivity) (box_nn u)
  refine (Probe.weighted_cauchy univ a b _ pa pb ?_).trans ?_
  · intro x _
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (local_weighted C h u v m z x) (sq_nonneg _)).trans_eq ?_
    unfold a b l
    ring
  refine (mul_le_mul_of_nonneg_left (box_energy C u v z)
    (sum_nonneg (s := univ) fun x _ => pa x)).trans_eq ?_
  rw [mul_left_comm,← mul_assoc]
  rfl


end Tent
end Gap

end PD3
