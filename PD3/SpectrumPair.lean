module

public import PD3.SpectrumWeighted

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
private theorem add_fee {A B C V H U : ℝ} (b : 0 ≤ B) (c : 0 ≤ C)
    (v : 0 ≤ V) (u : V ≤ U) :
    A*U + (C*V + H) ≤ (A+B+C)*U + H := by
  linarith only [mul_nonneg b (v.trans u),mul_le_mul_of_nonneg_left u c]

theorem Bound.pair {V S Y Z A B₁ H W : ℝ}
    (a : Bound K M d τ e V S Y Z) (m : Fits M N d)
    (v : 0 ≤ V) (y : 0 ≤ Y) (z : 0 ≤ Z) (g : 0 ≤ A) (k : 0 ≤ B₁)
    (u : 0 ≤ W) (h : 0 ≤ H) (F : (X → ℝ) → ℝ) (G : Ground X)
    (w : F (fun _ => 1) ≤ A*(V+Y+Z/d) + (W*V + H))
    (b : ∀ i ≤ τ, d ≤ 2^i → (∑ x, F (Tent.weight G (2^i) x)) ≤
      B₁*(V+Y/d+Z/N) + (W*V + H)) :
    M*sumCost G M d τ F ≤ invoice M K d τ e V S (A+B₁+W) H := by
  refine a.weighted m v y z (by positivity) h F G
    (w.trans (add_fee k u v (le_add_of_le_of_nonneg (le_add_of_nonneg_right y) (by positivity)))) ?_
  intro i l q
  rw [add_comm A B₁]
  exact (b i l q).trans (add_fee g u v (by
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)))

def risk (V K : ℝ) := (1+V)*(6*(K*V)^2)

theorem risk_pos {V : ℝ} (v : 0 ≤ V) (K : ℝ) : 0 ≤ risk V K := by
  unfold risk
  positivity

theorem risk_main {V : ℝ} (v : 0 ≤ V) (K : ℝ) (P : Prop) :
    6*(K*V)^2 * ind P ≤ risk V K * ind P :=
  mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
    (le_add_of_nonneg_right v)) (ind_mem P).1

theorem risk_band {V : ℝ} (_v : 0 ≤ V) (K L : ℝ) (P : Prop) :
    V*(L+6*(K*V)^2 * ind P) ≤ L*V + risk V K * ind P := by
  unfold risk
  linarith only [mul_nonneg (show 0 ≤ 6*(K*V)^2 by positivity) (ind_mem P).1]

end Spectrum
end Gap

end PD3
