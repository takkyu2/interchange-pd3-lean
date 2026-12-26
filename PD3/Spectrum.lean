module

public import PD3.PowerPayment
public import PD3.SurveyDiagonal

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}

/-- First the ordinary displacement. The other coordinates are tent
averages on dyadic spatial scales. -/
abbrev Index (X : Type) (τ : ℕ) := Unit ⊕ Fin (τ+1) × X

def coeff (M : ℝ) (d τ : ℕ) : Index X τ → ℝ
  | .inl _ => 1
  | .inr (i,_) => if d ≤ 2^i.val then M else 0

def wave (G : Ground X) (τ : ℕ) : Index X τ → X → ℝ
  | .inl _ => fun _ => 1
  | .inr (i,x) => Tent.weight G (2^i.val) x

omit [Fintype X] in
theorem coeff_pos (h : 0 ≤ M) (d τ : ℕ) (i : Index X τ) : 0 ≤ coeff M d τ i := by
  rcases i with i|⟨i,x⟩
  · exact zero_le_one
  rw [coeff]
  split <;> positivity

omit [Fintype X] in
theorem wave_unit (G : Ground X) (τ : ℕ) (i : Index X τ) (x : X) :
    |wave G τ i x| ≤ 1 := by
  rcases i with i|⟨i,y⟩
  · simp [wave]
  exact Probe.tent_unit G (by positivity) _ _

def sumCost (G : Ground X) (M : ℝ) (d τ : ℕ) (F : (X → ℝ) → ℝ) :=
  ∑ i, coeff M d τ i * F (wave G τ i)

theorem split_cost (G : Ground X) (M : ℝ) (d τ : ℕ) (F : (X → ℝ) → ℝ) :
    sumCost G M d τ F = F (fun _ => 1) + M *
      ∑ k ∈ range (τ+1), if d ≤ 2^k then ∑ x, F (Tent.weight G (2^k) x) else 0 := by
  rw [sumCost,Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range,mul_sum]
  simp only [wave,coeff,one_mul,ite_mul,zero_mul,← mul_sum]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases k : d ≤ 2^i.val <;> simp [k,mul_sum]

end Spectrum
end Gap

end PD3
