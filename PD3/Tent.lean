module

public import PD3.WindingTrace

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Tent

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N J j k r R : ℕ} (C : Chart 3 N G)

def peak (G : Ground X) (r : ℕ) (x y : X) : ℝ := (↑(r-G.dist x y) : ℝ)

def layer (G : Ground X) (k : ℕ) (x y : X) := ind (G.dist x y ≤ k)

omit [DecidableEq X] [Fintype X] in
theorem peak_sum (r : ℕ) (x y : X) :
    peak G r x y = ∑ k ∈ range r, layer G k x y := by
  induction r with
  | zero => simp [peak]
  | succ r ih =>
    rw [sum_range_succ,← ih]
    by_cases e : G.dist x y ≤ r
    · simp [layer,ind_true e,peak,Nat.succ_sub e]
    simp [layer,e,peak,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge e),
      Nat.sub_eq_zero_of_le (Nat.lt_of_not_ge e)]

omit [DecidableEq X] [Fintype X] in
theorem bounds (r : ℕ) (x y : X) : 0 ≤ peak G r x y ∧ peak G r x y ≤ r := by
  unfold peak
  exact ⟨by positivity,by exact_mod_cast Nat.sub_le ..⟩

omit [DecidableEq X] [Fintype X] in
theorem slope (r : ℕ) (x : X) {e : Bond X} (b : e ∈ G.edges) :
    |peak G r x e.x - peak G r x e.y| ≤ 1 := by
  obtain ⟨s,t⟩ := G.step x e b
  unfold peak
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add] <;> norm_cast <;> omega

def toll (r : ℕ) := ∑ k ∈ range r, 1 / ((k:ℝ)+1)

theorem toll_step (r : ℕ) (b : 0 < r) : toll (2*r) ≤ toll r + 1 := by
  have p : 0 < (r:ℝ) := by positivity
  unfold toll
  rw [two_mul,sum_range_add]
  apply add_le_add_right
  refine (sum_le_card_nsmul _ _ (1/(r:ℝ)) ?_).trans_eq ?_
  · intro i _
    apply one_div_le_one_div_of_le p
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  rw [card_range,nsmul_eq_mul]
  field_simp

theorem toll_le (b : r ≤ 2^j) : toll r ≤ (j:ℝ)+1 := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono b) (fun _ _ _ => by positivity)).trans ?_
  clear b
  change toll (2^j) ≤ _
  induction j with
  | zero => simp [toll]
  | succ j ih =>
    rw [pow_succ']
    exact (toll_step _ (by positivity)).trans (by push_cast; gcongr)


def margin (k d : ℕ) : ℝ := if d ≤ k then 1 / ((↑(k-d):ℝ)+1) else 0

theorem margin_nonneg (k d : ℕ) : 0 ≤ margin k d := by unfold margin; split <;> positivity

theorem margin_sum (r d : ℕ) :
    (∑ k ∈ range r, margin k d) ≤ toll r := by
  have e : (∑ k ∈ range r, margin k d) ≤ ∑ k ∈ range (d+r), margin k d :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => margin_nonneg ..)
  rw [sum_range_add,sum_eq_zero (fun i (h : i ∈ range d) => by
    simp [margin,not_le.mpr (mem_range.mp h)]),zero_add] at e
  simpa only [margin,le_add_iff_nonneg_right,Nat.zero_le,↓reduceIte,Nat.add_sub_cancel_left,
    toll] using e


end Tent
end Gap

end PD3
