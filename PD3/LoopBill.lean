module

public import PD3.CycleBand

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Wind
open Pin PD3.Dyadic
variable {s : ℝ} {n m a M i : ℕ} {ω : Ω} {C : Finset Loc}

def restrictedTerm (s : ℝ) (n a M m : ℕ) (x : Loc) (ω : Ω) :=
  siteTerm s n (m-1) m x ω * ind (a+m < life s n x ω ∧ life s n x ω ≤ M)

theorem term_nn (s : ℝ) (n a M m : ℕ) (x : Loc) (ω : Ω) :
    0 ≤ restrictedTerm s n a M m x ω := by
  refine mul_nonneg ?_ (ind_mem _).1
  unfold siteTerm timeSq
  split <;> positivity

theorem against (h : C ∈ loops s n ω) (u : C.card ≤ M) (v : a+m < C.card)
    {x : Loc} (hx : x ∈ C) :
    restrictedTerm s n a M m x ω = (S s n ω x m 0:ℝ)^2 := by
  rw [restrictedTerm,siteTerm,Pin.duration s n ω (loop_sub h hx),loop_length h hx,
    ite_eq_left (by omega : m-1 < C.card),ind_true ⟨v,u⟩,mul_one,timeSq]

def billAt (s : ℝ) (n a M : ℕ) (ω : Ω) (x : Loc) :=
  4 * ∑ i ∈ range (scales n), restrictedTerm s n a M (2^i) x ω / (2:ℝ)^i

theorem bill_nn (s : ℝ) (n a M : ℕ) (ω : Ω) (x : Loc) : 0 ≤ billAt s n a M ω x :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => div_nonneg (term_nn ..) (by positivity))

theorem loop_bill (h : C ∈ loops s n ω) (b : 2*a+1 < C.card) (u : C.card ≤ M) :
    (D s n ω C 0:ℝ)^2 ≤ ∑ x ∈ C, billAt s n a M ω x := by
  obtain ⟨i,hi,y,z⟩ := selected_size h b
  refine (loop_cs h (by positivity) z).trans ?_
  rw [sum_div,mul_sum]
  apply sum_le_sum
  intro x hx
  rw [← against h u y hx,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun j => restrictedTerm s n a M (2^j) x ω / (2:ℝ)^j)
    (fun j _ => div_nonneg (term_nn ..) (by positivity)) hi) (by norm_num)

end Gap.Wind

end PD3
