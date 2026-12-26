module

public import PD3.RewindBlocks
public import PD3.PhysicalGap
public import PD3.MeshRate

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Rewind
open Current Current.PeriodFlow

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]

open Slots Torus MeshLift
set_option synthInstance.maxSize 512

variable {n m T : ℕ} {s : ℝ}

abbrev board (A B : Finset (Point 3 n)) (x : Point 3 n) (w : Indices 3 n s m → Bool) :=
  Probe.mk (table n s m) (gates n s m) A B x w

def cost (n : ℕ) (s : ℝ) :=
  vol (Point 3 n) * (2 * ((bonds 3 n).card:ℝ)^2 * s * ((bonds 3 n).card * s + 2))

theorem on_grid (A B : Finset (Point 3 n)) (x : Point 3 n) (w : Indices 3 n s m → Bool)
    (G : Ground (Point 3 n)) (d : Fin 3) (j : 0 < T) (hs : 0 < s) (h : stepSize s m ≤ 1) :
    (board A B x w).imbalance G T (direction d) ≤ cost n s * stepSize s m := by
  let D := board A B x w
  let I := Indices 3 n s m
  let q := chance s m
  let b : ℝ := (bonds 3 n).card
  let k : ℝ := slots s m
  obtain ⟨nq,sq,_,ku,_⟩ := mesh_bounds G hs m h
  have n₀ : 0 ≤ q := nq.le
  have r (i : I) : (D.p i).mass true = q := equal_rate hs _ _ _
  have u (y : Point 3 n) :
      |(joint D.p).E (fun z => (D.wired z).signed (direction d) (Tent.weight G T y))| ≤
        2 * (k * (b^2 * fee I q)) := by
    let φ := Tent.weight G T y
    let g : ↥(bonds 3 n) → Letter (Point 3 n) :=
      fun e => (bond e,ind (e.val.2 = d) * φ (bond e).x)
    have e : D.C.order.map (fun i => (D.C.edge i,D.weightedField (direction d) φ i)) =
        copies (slots s m) ((sweep (bonds 3 n)).map g) := const_order s _ m g
    have t (i : I) : |D.weightedField (direction d) φ i| ≤ 1 := by
      rw [Probe.weightedField,abs_mul]
      have t₀ : |direction d i| ≤ 1 := by unfold direction ind; split <;> norm_num
      exact (mul_le_of_le_one_left (abs_nonneg _) t₀).trans (Probe.tent_unit G j y _)
    have v (z : I → Bool) : |(D.wired z).signed (direction d) φ| ≤ 2 * size z := by
      apply (abs_sum_le_sum_abs ..).trans
      apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _).trans
      exact Wind.firing_mass D.C t z
    simpa only [List.length_map,sweep_length] using expectation D (direction d) φ r n₀ v e
  unfold Probe.imbalance
  refine (sum_le_card_nsmul _ _ _ (fun y _ => u y)).trans ?_
  rw [nsmul_eq_mul,card_univ,cost]
  have z : Fintype.card I = (bonds 3 n).card * slots s m := by
    simp [I,Indices,Inputs,Gate,slots]
    ring
  rw [fee,z,Nat.cast_mul]
  have hj : 0 ≤ k := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  change vol (Point 3 n) * (2 * (k * (b^2 * (q^2 * (b*k*q + 2))))) ≤
    vol (Point 3 n) * (2 * b^2 * s * (b*s+2)) * stepSize s m
  rw [mul_assoc (vol _) _ (stepSize s m),
    show 2 * (k * (b^2 * (q^2 * (b*k*q+2)))) = 2*b^2*(k*q)*(b*(k*q)+2)*q by ring]
  change k * q ≤ s at ku
  change q ≤ stepSize s m at sq
  unfold vol
  gcongr


theorem imbalance_zero (G : Ground (Point 3 n)) (d : Fin 3) (j : 0 < T) (hs : 0 < s)
    (A B : ℕ → Finset (Point 3 n)) (x : ℕ → Point 3 n)
    (w : ∀ m, Indices 3 n s m → Bool) :
    Tendsto (fun m => (board (A m) (B m) (x m) (w m)).imbalance G T (direction d))
      atTop (𝓝 0) := by
  have t := (limit_size s).const_mul (cost n s)
  rw [mul_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun m => sum_nonneg fun _ _ => abs_nonneg _)
    ?_ t
  filter_upwards [(limit_size s).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with m hm using on_grid (A m) (B m) (x m) (w m) G d j hs hm


end Rewind
end Gap

end PD3
